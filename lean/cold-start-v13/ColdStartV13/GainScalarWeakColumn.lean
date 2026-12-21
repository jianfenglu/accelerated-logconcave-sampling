import ColdStartV13.GainSkewScalar
import ColdStartV13.GainWeakDivergence

/-! The column-wise weak divergence of the actual scalar skew clock,
after removing the truly ancillary Gaussian row. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter
open scoped NNReal Topology
namespace ColdStartV13.GainScalarWeakColumn

noncomputable section

open ColdStartV13.GainSkewScalar ColdStartV13.GainWeakDivergence ColdStartV13.GainSkew
open ColdStartV13.GainCenterField ColdStartV13.GainPath ColdStartV13.GainFlow
open ColdStartV13.GibbsCurvature ColdStartV13.GainFieldLipschitz
open ColdStartV13.ForceMixing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
open private trajectories_eq from ColdStartV13.GainGlobal
open private positive_gaussian_bump deriv_axisGain axisGain_c1 axis_path_split
  actualVelocity_axis split_equiv split_inverse_contDiff split_gain_M pairForce_axis
  from ColdStartV13.GainSkewScalar

set_option maxHeartbeats 1000000 in
/-- Exact scalar weak adjoint identity for the column used in the
clock, obtained from the genuine two-row weak gain differentiation.
It is not inferred from stationarity by inserting an unbounded test. -/
theorem v13_scalar_weak_col_divergence {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1) :
    let F := scaledPotential U a
    let μ := gibbs F
    let Γ := stdGaussian E
    ∃ A : E×E→ℝ→E,
      (∀ p, A p 0 = p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (A p)
        (-r • axisForce μ F r p.1 t (A p t)) (Icc 0 s) t) ∧
      (∀ t ∈ Icc 0 s, ContDiff ℝ 1 (fun p => A p t)) ∧
      ∀ t ∈ Icc 0 s, ∀ x : E, ∃ φ : E≃E, (∀ w, φ w = A (x,w) t) ∧
        ContDiff ℝ 1 φ ∧ ContDiff ℝ 1 φ.symm ∧
        let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) t) x))
        let S := fun w => axisForce μ F r x t (φ w) - meanForce μ F r x
        ∀ ψ : E→ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ v : E,
          (∫ w, ψ w * inner ℝ (S w) v ∂Γ) =
            ∫ w, fderiv ℝ ψ w (M w v) ∂Γ := by
  intro F μ Γ
  have hDisk (t : ℝ) (ht : t ∈ Icc 0 s) : axisGain t ∈ disk := by
    change t^2+(0:ℝ)^2 < 1
    have hh : t < 1 := ht.2.trans_lt hs1
    nlinarith [mul_pos (sub_pos.mpr hh) (show 0 < 1+t by linarith [ht.1])]
  obtain ⟨Y,hY,hYC,hΦ⟩ := v13_gain_skew_weak_stationary hk ha hr hr1 hU hsc hLip x₀ hmode
    axisGain axisGain_c1 hs hDisk rfl
  let a₀ : ℝ≥0 := ⟨a,ha.le⟩
  let K : ℝ≥0 := 2 * ‖r‖₊^2 * a₀ * ‖((1,0):Gain)‖₊
  have hLo (x : E) (t : ℝ) (ht : t ∈ Icc 0 s) :
      LipschitzWith K (actualVelocity μ F r x axisGain t) := by
    exact (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hDisk t ht)
        (deriv axisGain t)).weaken (by simp [K,deriv_axisGain,a₀])
  obtain ⟨Y',hY',hW⟩ := v13_gain_weak_gaussian_divergence hk ha hr hr1 hU hsc hLip x₀ hmode
    axisGain axisGain_c1 hs hDisk rfl
  have hYY (p : State E) (t : ℝ) (ht : t ∈ Icc 0 s) : Y p t = Y' p t :=
    trajectories_eq (hLo p.1) (hY p).2 (hY' p).2
      ((hY p).1.trans (hY' p).1.symm) ht
  let A := fun (p : E×E) (t : ℝ) => (Y (p.1,(p.2,0)) t).1
  have hDecomp (p : State E) (t : ℝ) (ht : t ∈ Icc 0 s) :
      Y p t = (A (p.1,p.2.1) t,p.2.2) :=
    axis_path_split hs hLo Y hY p.1 p.2 t ht
  have hAC (t : ℝ) (ht : t ∈ Icc 0 s) : ContDiff ℝ 1 (fun p => A p t) :=
    contDiff_fst.comp ((hYC t ht).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  refine ⟨A,fun p => ?_,hAC,fun t ht x => ?_⟩
  · refine ⟨by simp [A,(hY (p.1,(p.2,0))).1],fun t ht => ?_⟩
    have h := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt.comp_hasDerivWithinAt t
      ((hY (p.1,(p.2,0))).2 t ht)
    rw [actualVelocity_axis] at h
    exact h
  obtain ⟨Φ,hΦY,hΦC,hΦI,_,_,_⟩ := hΦ t ht x
  have hF (z : E×E) : Φ z = (A (x,z.1) t,z.2) := (hΦY z).trans (hDecomp (x,z) t ht)
  obtain ⟨φ,hφA,hφs⟩ := split_equiv Φ (fun w => A (x,w) t) hF
  have hφC : ContDiff ℝ 1 φ := by
    have hEq : (⇑φ : E→E) = fun w => A (x,w) t := funext hφA
    rw [hEq]
    exact (hAC t ht).comp (contDiff_const.prodMk contDiff_id)
  have hφI := split_inverse_contDiff Φ φ hΦI hφs
  obtain ⟨Φ',hΦ'Y,hWeak⟩ := hW t ht x
  have hΦΦ : Φ' = Φ := Equiv.ext (fun z =>
    (hΦ'Y z).trans ((hYY (x,z) t ht).symm.trans (hΦY z).symm))
  have hYEq : ∀ z, (fun u => Y' (u,z) t) = fun u => Y (u,z) t :=
    fun z => funext (fun u => (hYY (u,z) t ht).symm)
  simp_rw [hΦΦ,hYEq] at hWeak
  let M := fun w => -((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun b => A (b,w) t) x))
  let S := fun w => axisForce μ F r x t (φ w)-meanForce μ F r x
  let M₃ := fun z => -((fderiv ℝ Φ.symm (Φ z)).comp (fderiv ℝ (fun b => Y (b,z) t) x))
  let S₃ := fun z => pairForce μ F r x (axisGain t) (Φ z)-meanForce μ F r x
  have hMM (z : E×E) (g : E) : M₃ z g = (M z.1 g,0) :=
    split_gain_M Φ φ (fun p => A p t) (fun p => Y p t) x (hAC t ht) hφI
      hφs (fun p => hDecomp p t ht) hF hφA z g
  have hSS (z : E×E) : S₃ z = S z.1 := by
    simp only [S₃,S,pairForce_axis,hF,hφA]
  refine ⟨φ,hφA,hφC,hφI,fun ψ hψ hψs v => ?_⟩
  obtain ⟨χ,hχ,hχs,hχpos⟩ := positive_gaussian_bump (E:=E)
  let g := fun z : E×E => ψ z.1*χ z.2
  have hg : ContDiff ℝ 1 g := (hψ.comp contDiff_fst).mul ((hχ.of_le (by norm_num)).comp contDiff_snd)
  have hgs : HasCompactSupport g := by
    refine HasCompactSupport.intro (hψs.prod hχs) (fun z hz => ?_)
    by_cases hp : z.1 ∈ tsupport ψ
    · have hn : z.2 ∉ tsupport χ := fun hs => hz ⟨hp,hs⟩
      simp [g,image_eq_zero_of_notMem_tsupport hn]
    · simp [g,image_eq_zero_of_notMem_tsupport hp]
  have hD (z : E×E) : fderiv ℝ g z (M₃ z v) = (fderiv ℝ ψ z.1 (M z.1 v))*χ z.2 := by
    have h₁ := ((hψ.differentiable one_ne_zero z.1).hasFDerivAt).comp z
      (ContinuousLinearMap.fst ℝ E E).hasFDerivAt
    have h₂ := ((hχ.differentiable (by norm_num) z.2).hasFDerivAt).comp z
      (ContinuousLinearMap.snd ℝ E E).hasFDerivAt
    have h := (h₁.mul h₂).fderiv
    change fderiv ℝ g z = _ at h
    rw [h,hMM]
    simp [mul_comm]
  have h := hWeak g hg hgs v
  change (∫ z, g z * inner ℝ (S₃ z) v ∂(Γ.prod Γ)) =
    ∫ z, fderiv ℝ g z (M₃ z v) ∂(Γ.prod Γ) at h
  simp_rw [hSS,hD,g] at h
  have hL : (∫ z : E×E, ψ z.1*χ z.2*inner ℝ (S z.1) v ∂(Γ.prod Γ)) =
      (∫ z : E×E, (ψ z.1*inner ℝ (S z.1) v)*χ z.2 ∂(Γ.prod Γ)) :=
    integral_congr_ae (ae_of_all _ (fun z => by ring))
  rw [hL,integral_prod_mul (fun w => ψ w * inner ℝ (S w) v) χ,
    integral_prod_mul (fun w => fderiv ℝ ψ w (M w v)) χ] at h
  exact mul_right_cancel₀ hχpos.ne' h

end
end ColdStartV13.GainScalarWeakColumn
