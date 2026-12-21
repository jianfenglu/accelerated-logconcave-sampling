import ColdStartV13.GainClockSecond
import ColdStartV13.GainActualForwardClock

/-! The true second autonomous-clock derivative on every horizontal
prefix, including the manuscript's terminal skew clock. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology

namespace ColdStartV13.GainActualClockSecond
open ColdStartV13.GainClockJets ColdStartV13.GainClockSecond
open ColdStartV13.GainActualForwardClock ColdStartV13.GainSkewFlow
open ColdStartV13.GainForwardClock ColdStartV13.GainSkewRegularity
open ColdStartV13.GainSkewScalar ColdStartV13.GaussianConvolution
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 900000 in
/-- The second clock jet of the actual zero-angle physical force at any
horizontal prefix agrees with the exact quadratic-in-spare-row formula.
It is the same Gaussian-invariant ODE and the same gain paths as the
scalar skew/force-centering theorem; the input potential stays C¹,¹.
Both derivative and squared-integral identities include the two clock
endpoints, with derivatives taken within the closed interval. -/
theorem v13_actual_second_clock_jet {U : E→ℝ} {κ a r s : ℝ}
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
        ∀ t ∈ Icc 0 s, ∀ u ∈ Icc 0 1,
          (∀ p, iteratedDerivWithin 2 (fun v => Q t (Ψ v p).1) (Icc 0 1) u =
            skewAcceleration δ M B (Q t) (Ψ u p)) ∧
          (∫ p, ‖iteratedDerivWithin 2 (fun v => Q t (Ψ v p).1) (Icc 0 1) u‖^2 ∂Γ) =
            ∫ p, ‖skewAcceleration δ M B (Q t) p‖^2 ∂Γ := by
  intro F μ Γ
  obtain ⟨A,φ,hφ,hA,Ψ,hΨ0,hΨ,hΨm,_⟩ := v13_scalar_skew_gaussian_flow hk ha hr hr1 hU hsc
    hLip x₀ hmode hs hs1 x δ hδ
  obtain ⟨A',hA',hAC',_,hΦ⟩ := v13_scalar_skew_is_c1 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hK (q : ℝ) (hq : 0 < q) (hqr : q ≤ r) : LipschitzWith K (meanForce μ F q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqr.trans hr1)
  have hAA (p : E×E) (t : ℝ) (ht : t ∈ Icc 0 s) : A p t = A' p t :=
    axis_paths_agree A A' (meanForce μ F) hr hs hs1 K hK hA hA' p t ht
  have hAC (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ 2 (fun p => A p t) := by
    rw [show (fun p => A p t) = (fun p => A' p t) from funext (fun p => hAA p t ht)]
    exact hAC' t ht
  have hsS : s ∈ Icc 0 s := right_mem_Icc.mpr hs.le
  obtain ⟨φ',hφ',_,_,hM',_,_⟩ := hΦ s hsS x
  have hφφ : φ = φ' := Equiv.ext (fun w => (hφ w).trans ((hAA (x,w) s hsS).trans (hφ' w).symm))
  have hAs : (fun p => A p s) = fun p => A' p s :=
    funext (fun p => hAA p s hsS)
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) s) x))
  let Q := fun (t : ℝ) (w : E) => axisForce μ F r x t (A (x,w) t)
  let B := fun w => meanForce μ F r x - Q s w
  let V := skewVelocity δ M B
  have hM : ContDiff ℝ 1 M := by
    have hEq : M = (fun w => -((fderiv ℝ φ'.symm (φ' w)).comp
        (fderiv ℝ (fun b => A' (b,w) s) x))) := by
      funext w
      unfold M
      rw [hφφ, show (fun b => A (b,w) s) = (fun b => A' (b,w) s) from
        funext (fun b => congrFun hAs (b,w))]
    rw [hEq]
    exact hM'
  have hV (u : ℝ) (hu : u ∈ Icc 0 1) (p : E×E) :
      HasDerivAt (fun v => Ψ v p) (V (Ψ u p)) u := by
    unfold V skewVelocity M B Q
    rw [← hφ]
    exact hΨ u hu p
  have hf := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hQ (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ 2 (Q t) := by
    let q := r*Real.sqrt (1-t^2)
    have hq : 0 < q := by
      apply mul_pos hr (Real.sqrt_pos.mpr _)
      have ht1 := ht.2.trans_lt hs1
      nlinarith [mul_pos (sub_pos.mpr ht1) (show 0 < 1+t by linarith [ht.1])]
    let c := fun w => x + (r*t) • A (x,w) t
    have hc : ContDiff ℝ 2 c := contDiff_const.add (contDiff_const.smul
      ((hAC t ht).comp (contDiff_const.prodMk contDiff_id)))
    have hcomp := hf.comp (s:=univ) (contDiff_const.prodMk (f:=fun _ : E => q) hc).contDiffOn
      (fun _ _ => show q ∈ Ioi (0:ℝ) ∧ _ ∈ (univ : Set E) from ⟨hq,mem_univ _⟩)
    change ContDiff ℝ 2 (fun w => meanForce μ F q (c w))
    exact contDiffOn_univ.mp hcomp
  have hVC : ContDiff ℝ 1 V :=
    (contDiff_const (c:=δ)).smul (((hM.comp contDiff_fst).clm_apply contDiff_snd).prodMk
      (((contDiff_const (c:=meanForce μ F r x)).sub ((hQ s hsS).of_le (by norm_num))).comp contDiff_fst))
  refine ⟨A,φ,hφ,hA,Ψ,hΨ0,hV,hΨm,fun t ht u hu => ?_⟩
  have hQc : ContDiff ℝ 2 (fun p : E×E => Q t p.1) := (hQ t ht).comp contDiff_fst
  have hV' : ContDiff ℝ (((2-1:ℕ):WithTop ℕ∞)) V := by simpa only [Nat.reduceSub,Nat.cast_one] using hVC
  have hQc' : ContDiff ℝ ((2:ℕ):WithTop ℕ∞) (fun p : E×E => Q t p.1) := by
    simpa only [Nat.cast_ofNat] using hQc
  refine ⟨fun p => ?_,?_⟩
  · rw [clockJet_eq_iteratedDerivWithin V (fun p => Q t p.1) (by norm_num) Ψ hV
      2 hV' hQc' p hu]
    exact skew_second_clockJet δ M B (Q t) hM (hQ t ht) (Ψ u p)
  · rw [clockJet_square_of_invariant V (fun p => Q t p.1) Γ (by norm_num) Ψ hV hΨm
      2 hV' hQc' hu]
    simp_rw [show ∀ p, clockJet V (fun p => Q t p.1) 2 p = _ from
      skew_second_clockJet δ M B (Q t) hM (hQ t ht)]
    rfl

end
end ColdStartV13.GainActualClockSecond
