import ColdStartV13.GainClockSecond
import ColdStartV13.GainSkewAllOrders
import ColdStartV13.GainActualForwardClock

/-! All-order genuine zero-angle physical clock jets and stationarity. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainActualClockAll
open ColdStartV13.GainClockJets ColdStartV13.GainClockSecond
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewFlow
open ColdStartV13.GainForwardClock ColdStartV13.GainSkewRegularity
open ColdStartV13.GainSkewScalar ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainSkewAllOrders ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainCenterField
open private actualVelocity_axis from ColdStartV13.GainSkewScalar

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 900000 in
/-- For each finite order there is an actual Gaussian-stationary
clock witness and the true zero-angle physical force, with all its
indicated clock jets given exactly by the autonomous Lie recursion.
This proves removal of the flow in the integrated square, not a
quantitative bound on this square. -/
theorem v13_actual_clock_all_jets (n : ℕ) {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (x : E) (δ : ℝ) (hδ : 0 < δ) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := (stdGaussian E).prod (stdGaussian E)
    ∃ A : E×E→ℝ→E, ∃ φ : E≃E, (∀ w, φ w = A (x,w) s) ∧
      (∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
      let Q := fun (t : ℝ) (w : E) => axisForce μ F r x t (A (x,w) t)
      let B := fun w => meanForce μ F r x - Q s w
      let V := skewVelocity δ M B
      ∃ Ψ : ℝ→(E×E)→(E×E),
        (∀ p, Ψ 0 p = p) ∧
        (∀ u ∈ Icc 0 1, ∀ p, HasDerivAt (fun v => Ψ v p) (V (Ψ u p)) u) ∧
        (∀ u ∈ Icc 0 1, Measure.map (Ψ u) Γ = Γ) ∧
        ContDiff ℝ (n:WithTop ℕ∞) V ∧
        ∀ t ∈ Icc 0 s, ContDiff ℝ (n:WithTop ℕ∞) (Q t) ∧ ∀ u ∈ Icc 0 1,
          (∀ p, iteratedDerivWithin n (fun v => Q t (Ψ v p).1) (Icc 0 1) u =
            clockJet V (fun p => Q t p.1) n (Ψ u p)) ∧
          (∫ p, ‖iteratedDerivWithin n (fun v => Q t (Ψ v p).1) (Icc 0 1) u‖^2 ∂Γ) =
            ∫ p, ‖clockJet V (fun p => Q t p.1) n p‖^2 ∂Γ := by
  intro F μ Γ
  obtain ⟨A,φ,hφ,hA,Ψ,hΨ0,hΨ,hΨm,_⟩ := v13_scalar_skew_gaussian_flow hk ha hr hr1 hU hsc
    hLip x₀ hmode hs hs1 x δ hδ
  have hsS : s ∈ Icc 0 s := right_mem_Icc.mpr hs.le
  let Y := fun p : State E => fun t => (A (p.1,p.2.1) t,p.2.2)
  have hDisk (t : ℝ) (ht : t ∈ Icc 0 s) : axisGain t ∈ disk := by
    change t^2+(0:ℝ)^2 < 1
    have hh : t < 1 := ht.2.trans_lt hs1
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+t by linarith [ht.1])]
  have hY (p : State E) : Y p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (Y p)
      (actualVelocity μ F r p.1 axisGain t (Y p t)) (Icc 0 s) t := by
    refine ⟨by simp [Y,(hA (p.1,p.2.1)).1], fun t ht => ?_⟩
    rw [actualVelocity_axis]
    exact ((hA (p.1,p.2.1)).2 t ht).prodMk (hasDerivWithinAt_const t (Icc 0 s) p.2.2)
  have hAxis : ContDiff ℝ ((((n+1):ℕ):WithTop ℕ∞)+1) axisGain :=
    contDiff_id.prodMk contDiff_const
  obtain ⟨_,hCY⟩ := v13_gain_path_order (n+1) hk ha hr hr1 hU hsc hLip x₀ hmode axisGain
    hAxis hs hDisk Y hY
  let j := fun p : E×E => (p.1,(p.2,(0:E)))
  have hj : ContDiff ℝ ((n:WithTop ℕ∞)+1) j := contDiff_fst.prodMk
    (contDiff_snd.prodMk contDiff_const)
  have hAC (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ ((n:WithTop ℕ∞)+1) (fun p => A p t) := by
    have h := (hCY t ht).1
    simp only [Nat.cast_add,Nat.cast_one] at h
    exact contDiff_fst.comp (h.comp hj)
  have hφC : ContDiff ℝ ((n:WithTop ℕ∞)+1) φ := by
    rw [show (⇑φ : E→E) = fun w => A (x,w) s from funext hφ]
    exact (hAC s hsS).comp (contDiff_const.prodMk contDiff_id)
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (meanForce μ F q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  obtain ⟨A',hA',_,_,hΦ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  obtain ⟨φ',hφ',_,hφ'I,_,_,_⟩ := hΦ s hsS x
  have hAA (p : E×E) : A p s = A' p s :=
    axis_paths_agree A A' (meanForce μ F) hr hs hs1 K hK hA hA' p s hsS
  have hφφ : φ = φ' := Equiv.ext (fun w => (hφ w).trans ((hAA (x,w)).trans (hφ' w).symm))
  have hφI₁ : ContDiff ℝ 1 φ.symm := by rw [hφφ]; exact hφ'I.of_le (by norm_num)
  have hφI := equiv_inv_contDiff_succ n φ hφC hφI₁
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
  let Q := fun (t : ℝ) (w : E) => axisForce μ F r x t (A (x,w) t)
  let B := fun w => meanForce μ F r x - Q s w
  let V := skewVelocity δ M B
  have hM : ContDiff ℝ (n:WithTop ℕ∞) M := by
    have hCX : ContDiff ℝ (n:WithTop ℕ∞) (fun w : E => fderiv ℝ (fun b => A (b,w) s) x) := by
      have he (w : E) : fderiv ℝ (fun b => A (b,w) s) x =
          (fderiv ℝ (fun p => A p s) (x,w)).comp (ContinuousLinearMap.inl ℝ E E) := by
        have hd : Differentiable ℝ (fun p => A p s) :=
          (hAC s hsS).differentiable (by positivity)
        exact ((hd (x,w)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x w)).fderiv
      rw [show (fun w : E => fderiv ℝ (fun b => A (b,w) s) x) = _ from funext he]
      exact ((((hAC s hsS).fderiv_right (m:=(n:WithTop ℕ∞)) le_rfl)).comp
        (contDiff_const.prodMk contDiff_id)).clm_comp contDiff_const
    exact (((hφI.fderiv_right (m:=(n:WithTop ℕ∞)) le_rfl).comp
      (hφC.of_le (by simp))).clm_comp hCX).neg
  have hV (u : ℝ) (hu : u ∈ Icc 0 1) (p : E×E) :
      HasDerivAt (fun v => Ψ v p) (V (Ψ u p)) u := by
    unfold V skewVelocity M B Q
    rw [← hφ]
    exact hΨ u hu p
  have hf := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode n
  have hQ (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ (n:WithTop ℕ∞) (Q t) := by
    let q := r*Real.sqrt (1-t^2)
    have hq : 0 < q := by
      apply mul_pos hr (Real.sqrt_pos.mpr _)
      have ht1 := ht.2.trans_lt hs1
      nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < 1+t by linarith [ht.1])]
    let c := fun w => x + (r*t) • A (x,w) t
    have hc : ContDiff ℝ (n:WithTop ℕ∞) c := contDiff_const.add (contDiff_const.smul
      (((hAC t ht).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)))
    have hcomp := hf.comp (s:=univ) (contDiff_const.prodMk (f:=fun _ : E => q) hc).contDiffOn
      (fun _ _ => show q ∈ Ioi (0:ℝ) ∧ _ ∈ (univ : Set E) from ⟨hq,mem_univ _⟩)
    change ContDiff ℝ (n:WithTop ℕ∞) (fun w => meanForce μ F q (c w))
    exact contDiffOn_univ.mp hcomp
  have hVC : ContDiff ℝ (n:WithTop ℕ∞) V :=
    (contDiff_const (c:=δ)).smul (((hM.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      (((contDiff_const (c:=meanForce μ F r x)).sub (hQ s hsS)).comp contDiff_fst))
  refine ⟨A,φ,hφ,hA,Ψ,hΨ0,hV,hΨm,hVC,fun t ht => ⟨hQ t ht,fun u hu => ?_⟩⟩
  have hQc : ContDiff ℝ (n:WithTop ℕ∞) (fun p : E×E => Q t p.1) :=
    (hQ t ht).comp contDiff_fst
  have hV' : ContDiff ℝ ((n-1:ℕ):WithTop ℕ∞) V :=
    hVC.of_le (by exact_mod_cast Nat.sub_le n 1)
  exact ⟨fun p => clockJet_eq_iteratedDerivWithin V _ (by norm_num) Ψ hV n hV' hQc p hu,
    clockJet_square_of_invariant V _ Γ (by norm_num) Ψ hV hΨm n hV' hQc hu⟩

end
end ColdStartV13.GainActualClockAll
