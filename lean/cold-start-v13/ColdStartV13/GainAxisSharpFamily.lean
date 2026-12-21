import ColdStartV13.GainAxisSharpGeometry
import ColdStartV13.GainActualAxisVolterra

/-! The actual scalar-axis center and force are an analytic Banach path
with the sharp single-leg row mass. Identification is by contraction
of the exact Volterra equation, not agreement of a discretization. -/

open Set MeasureTheory Filter Finset
open scoped ContDiff NNReal
namespace ColdStartV13.GainAxisSharpFamily

noncomputable section

open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GainActualAxisVolterra ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.RegSpacePathForces
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowGainNorm ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowFiniteRecurrence ColdStartV13.ImplicitRowLeastBudget
open ColdStartV13.CumulantMajorant

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "X" => GainInput (J:=Unit) (ι:=ι)
open private prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private scaled_strongConvexOn from ColdStartV13.V13PosteriorForce

set_option maxHeartbeats 1800000 in
/-- Transfer the sharp positive-width, H=aI row budget to the true
physical axis path, including both normalized center and horizontal
Gaussian slots. The companion force path is analytic in the same
finite-dimensional inputs as a map into the sup-norm path space. -/
theorem actual_axis_sharp_family {U : V ι→ℝ} {κ a r s b e : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hb : s<b) (he : 0<e) (hSmall : a*(r*s)^2≤1/8)
    (A : ℝ→ℝ→V ι→V ι→V ι)
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
        (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
          (r*Real.sqrt (1-t^2-θ^2)) (y+(r*t) • A t θ y w)) t) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let h := r*Real.sqrt (1-s^2)
    let x := fun y : X => r • projectBlock none y
    let w := fun y : X => projectBlock (some ()) y
    let d := gainAffinePath r (column s) (ι:=ι)
    ∃ Y Q : X→C(UnitInterval,V ι),
      ContDiff ℝ ω Y ∧ ContDiff ℝ ω Q ∧
      (∀ y u, Y y u=x y+(r*s*(u:ℝ)) • A (s*(u:ℝ)) 0 (x y) (w y)) ∧
      (∀ y u, Q y u=f (radius r s u) (Y y u)) ∧
      ∀ (out : Option Unit) z (k : ℕ),0<k →
        (a*(r*s)^2)*(16*r)^k*h/h^k ∈ budgetSet
          (rowTensor (fun y t=>includeBlock out (extend (Y y) t))
            (fun y t=>includeBlock out (extend (d y) t)) z k)
          (fun _ v=>Real.sqrt (energy v)) := by
  intro F f h x w d
  let a₀ : NNReal := ⟨a,ha.le⟩
  let L : NNReal := ⟨(r*s)^2,sq_nonneg _⟩
  let τ := radius r s
  let g := column s
  let v := gainWeight r s
  let B := gainOperator (E:=V ι) v (fun j => theta j s) (tangent_integrable s)
  have hh : 0<h := (radius_bounds hr hr1 hs hs1 ⟨0,by norm_num⟩).1
  let p : NNReal := ⟨h/2,by positivity⟩
  have hτ (u : UnitInterval) : 0<τ u ∧ h≤τ u ∧ τ u≤1 := by
    have H := radius_bounds hr hr1 hs hs1 u
    exact ⟨H.1.trans_le H.2.1,H.2⟩
  have hp : 0<p := (show (0:ℝ)<h/2 by positivity)
  have hpr (u : UnitInterval) : 2*(p:ℝ)≤τ u := by
    change 2*(h/2)≤τ u
    linarith [(hτ u).2.1]
  have hZ : Integrable (fun z=>Real.exp (-F z)) volume :=
    scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk))
      hsc hU.continuous x₀ hmode)
  have hLF : LipschitzWith a₀ (fderiv ℝ F) := prior_scaled_lipschitz (hU.differentiable one_ne_zero) a₀ hLip
  let J : V ι→L[ℝ] V ι := Real.sqrt a • ContinuousLinearMap.id ℝ (V ι)
  have hF : ContDiff ℝ 1 F := by
    change ContDiff ℝ 1 (U ∘ J)
    exact hU.comp J.contDiff
  have hSF : StrongConvexOn Set.univ (a*κ⁻¹) F := scaled_strongConvexOn ha.le hsc
  have hCV : ConvexOn ℝ Set.univ F := strongConvexOn_zero.mp (hSF.mono (by positivity))
  have hf (c : ℝ) (hc : 0<c) (z : V ι) : posteriorForce F c z=f c z := by
    symm
    exact meanForce_eq_gradient_smoothed hF
      (ColdStartV13.GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip a₀) hZ hc z
  let P := pathForce F hZ τ (fun u => (hτ u).1)
  obtain ⟨Y,hY,hYY,hBudget⟩ := gain_center_solution_and_budget hk (show 0<a₀ from ha)
    hr hh hsc (hU.differentiable one_ne_zero) hLip x₀ hmode τ (fun u => (hτ u).2.1)
    (fun u => (hτ u).2.2) g (columnEnergy_le_one hs hs1)
    (fun j => theta j s) (tangent_integrable s) (L:=L) hSmall (signedMass_le hs)
  let Q := P ∘ Y
  have hQc : ContDiff ℝ ω Q := by
    apply ContDiff.comp _ hY
    exact contDiff_iff_contDiffAt.mpr (fun u =>
      (pathForce_analytic F (show 0<a₀ from ha) hF hCV hLF hZ τ (fun u => (hτ u).1) hp hpr u).contDiffAt)
  have hYE (y : X) : Y y-d y=B (P (Y y)) := by
    ext1 u
    have h := hYY y (u:ℝ)
    have hUeq : projIcc (0:ℝ) 1 zero_le_one (u:ℝ) = u := projIcc_of_mem zero_le_one u.2
    have hBv := gainOperator_kernel v (fun j => theta j s) (tangent_integrable s) (P (Y y)) (u:ℝ)
    rw [hUeq] at hBv
    change (Y y-d y) (projIcc (0:ℝ) 1 zero_le_one (u:ℝ)) =
        ∫ z,gainKernel v (fun j => theta j s) (u:ℝ) z • extend (P (Y y)) z ∂pathMeasure at h
    rw [hUeq] at h
    exact h.trans hBv.symm
  let Ya : X→C(UnitInterval,V ι) := fun y => ⟨fun u => x y+(r*s*(u:ℝ)) • A (s*(u:ℝ)) 0 (x y) (w y),by
    have hAA : ContinuousOn (fun t => A t 0 (x y) (w y)) (Set.Icc 0 s) := by
      intro t ht
      apply (hDt t ⟨by linarith [ht.1,hs.trans hb],ht.2.trans_lt hb⟩ 0
        (show |(0:ℝ)|≤e by simpa using he.le) (x y) (w y)).continuousAt.continuousWithinAt
    have hu : Continuous (fun u : UnitInterval => s*(u:ℝ)) := continuous_const.mul continuous_subtype_val
    have hm (u : UnitInterval) : s*(u:ℝ) ∈ Set.Icc 0 s :=
      ⟨mul_nonneg hs.le u.2.1,mul_le_of_le_one_right hs.le u.2.2⟩
    exact continuous_const.add ((continuous_const.mul continuous_subtype_val).smul
      (hAA.comp_continuous hu hm))⟩
  have hYa (y : X) : Ya y-d y=B (P (Ya y)) := by
    ext1 u
    change Ya y u-d y u = B (P (Ya y)) u
    unfold B v
    rw [axisAffine_eval,axisOperator_eval]
    have h := actual_forward_axis_center_volterra hk ha hr hU hsc hLip x₀ hmode hs hs1 hb he
      A hA₀ hDt (x y) (w y) (u:ℝ) u.2
    refine h.trans ?_
    congr 1
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    have hz' : z ∈ Set.Icc (0:ℝ) 1 := ⟨hz.1,hz.2.trans u.2.2⟩
    let t : UnitInterval := projIcc (0:ℝ) 1 zero_le_one z
    have ht : (t:ℝ)=z := congrArg Subtype.val (projIcc_of_mem zero_le_one hz')
    change f (r*Real.sqrt (1-(s*z)^2)) (x y+(r*s*z) • A (s*z) 0 (x y) (w y)) =
      posteriorForce F (τ t) (Ya y t)
    rw [hf (τ t) (hτ t).1]
    change f (r*Real.sqrt (1-(s*z)^2)) (x y+(r*s*z) • A (s*z) 0 (x y) (w y)) =
      f (r*Real.sqrt (1-(s*(t:ℝ))^2)) (x y+(r*s*(t:ℝ)) • A (s*(t:ℝ)) 0 (x y) (w y))
    rw [ht]
  have hB : ‖B‖₊≤L := by
    exact_mod_cast (gainOperator_norm_le (E:=V ι) v (fun j => theta j s) (tangent_integrable s)).trans
      (signedMass_le (r:=r) hs)
  have hL : LipschitzWith (L*(2*a₀)) (B ∘ P) :=
    (B.lipschitzWith.weaken hB).comp (pathForce_Lipschitz F (show 0<a₀ from ha) hF hCV hLF hZ τ (fun u => (hτ u).1))
  have hCon : (↑L:ℝ)*(2*(↑a₀:ℝ))<1 := by change (r*s)^2*(2*a)<1; nlinarith
  have hUnique (y : X) : Y y=Ya y := by
    have hI := hL.dist_le_mul (Y y) (Ya y)
    change dist (B (P (Y y))) (B (P (Ya y))) ≤ (↑(L*(2*a₀)):ℝ)*dist (Y y) (Ya y) at hI
    rw [← hYE,← hYa,dist_sub_right,NNReal.coe_mul,NNReal.coe_mul,NNReal.coe_ofNat] at hI
    apply dist_le_zero.mp
    by_contra! hpos
    exact (not_le_of_gt (mul_lt_of_lt_one_left hpos hCon)) hI
  refine ⟨Y,Q,hY,hQc,fun y u => congrArg (fun f : C(UnitInterval,V ι) => f u) (hUnique y),
    fun y u => hf (τ u) (hτ u).1 (Y y u),fun out z k hk' => ?_⟩
  have ht : 8*(2*r)=16*r := by ring
  have H := hBudget out z k hk'
  rw [ht] at H
  exact H

end
end ColdStartV13.GainAxisSharpFamily
