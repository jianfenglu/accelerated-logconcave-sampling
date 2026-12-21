import ColdStartV13.PhysicalHorizontalInverse
import ColdStartV13.GainHeatNormalizedOperator
import ColdStartV13.GainClockKDerivative

/-! The genuine next horizontal coefficient before the last Gaussian
adjoint. No gain is divided out. The only denominator is the true
positive observation width. -/
namespace ColdStartV13.PhysicalHorizontalSecondFlux

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.GainActualForwardClock
open ColdStartV13.GainSkewScalar ColdStartV13.PhysicalHorizontalInverse
open ColdStartV13.GainHeatNormalizedOperator ColdStartV13.GainClockKDerivative
open scoped NNReal ContDiff Topology
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι
local notation "E" => W→L[ℝ]W

omit [DecidableEq ι] in
set_option maxHeartbeats 850000 in
/-- Differentiate the actual adjoint column on a positive physical gain.
This is the exact integrand for the next outer Gaussian adjoint. -/
theorem actual_axis_second_flux {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (A : W×W→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x w h : W) {t : ℝ} (ht : t∈Ioo 0 s) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let R := fun u : ℝ=>Real.sqrt (1-u^2)
    let Y := fun u=>x+(r*u) • A (x,w) u
    let H := fun u=>fderiv ℝ (f (r*R u)) (Y u)
    let J := fun u=>(fderiv ℝ (fun z=>A (x,z) u) w).inverse
    let C := fun z=>r • J z ((H z).adjoint h)
    let dy := r • A (x,w) t+(r*t) • (-r • f (r*R t) (Y t))
    let M := (fderiv ℝ (fderiv ℝ (Function.uncurry f)) (r*R t,Y t) (-r*t/R t,dy)).comp
      (ContinuousLinearMap.inr ℝ ℝ W)
    HasDerivAt C ((r^3*t) • J t (H t ((H t).adjoint h))+r • J t (M.adjoint h)) t := by
  intro F f R Y H J C dy M
  have hsqt : 0<1-t^2 := by
    nlinarith [mul_pos (sub_pos.mpr (ht.2.trans hs1)) (show 0<1+t by linarith [ht.1])]
  have hR : 0<R t := Real.sqrt_pos.mpr hsqt
  have hρ : 0<r*R t := mul_pos hr hR
  have hHt : HasDerivAt (fun u=>r*R u) (-r*t/R t) t := by
    have h₀ : HasDerivAt (fun u : ℝ=>1-u^2) (-(2*t)) t := by
      simpa using ((hasDerivAt_id t).pow 2).const_sub 1
    have hh := (h₀.sqrt hsqt.ne').const_mul r
    refine hh.congr_deriv ?_
    change r * (-(2*t)/(2*R t)) = _
    field_simp [hR.ne']
  have htI : t∈Icc 0 s := Ioo_subset_Icc_self ht
  have htN : Icc 0 s∈𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hDt : HasDerivAt (A (x,w)) (-r • f (r*R t) (Y t)) t :=
    (((hA (x,w)).2 t htI).hasDerivAt htN)
  have hYt : HasDerivAt Y dy t := by
    have h := (((hasDerivAt_id t).const_mul r).smul hDt).const_add x
    simpa only [Y,dy,id_eq,mul_one,Pi.smul_apply',add_comm] using h
  let p := (r*R t,Y t)
  let S := Ioi (0:ℝ) ×ˢ (univ : Set W)
  have hS : IsOpen S := isOpen_Ioi.prod isOpen_univ
  have hp : p∈S := ⟨hρ,mem_univ _⟩
  let K := fun q : ℝ×W=>fderiv ℝ (f q.1) q.2
  let I := ContinuousLinearMap.inr ℝ ℝ W
  let L := (ContinuousLinearMap.compL ℝ W (ℝ×W) W).flip I
  have hF : ContDiffOn ℝ 2 (Function.uncurry f) S :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hF' : ContDiffAt ℝ 2 (Function.uncurry f) p :=
    (hF p hp).contDiffAt (hS.mem_nhds hp)
  have hK : K=ᶠ[𝓝 p] fun q=>L (fderiv ℝ (Function.uncurry f) q) := by
    filter_upwards [hS.mem_nhds hp] with q hq
    have h : DifferentiableAt ℝ (Function.uncurry f) q :=
      ((hF q hq).contDiffAt (hS.mem_nhds hq)).differentiableAt (by norm_num)
    exact (h.hasFDerivAt.comp q.2 (hasFDerivAt_prodMk_right (𝕜:=ℝ) q.1 q.2)).fderiv
  have hFD : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry f)) p :=
    hF'.fderiv_right (m:=1) (by norm_num)
  have hKD₀ := L.hasFDerivAt.comp p (hFD.differentiableAt one_ne_zero).hasFDerivAt
  have hKD := hKD₀.congr_of_eventuallyEq hK
  have hh₀ := hKD.comp_hasDerivAt t (hHt.prodMk hYt)
  have hH : HasDerivAt H M t := hh₀
  have hJ : HasDerivAt J ((r^2*t) • (J t).comp (H t)) t := by
    obtain ⟨_,h⟩ := actual_axis_inverse_gain_jet hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA x w
    exact ((h t htI).2.2.1).hasDerivAt htN
  let adj : E→L[ℝ]E := realAdjointCLM
  have hh : HasDerivAt (fun u=>(H u).adjoint h) (M.adjoint h) t :=
    ((ContinuousLinearMap.apply ℝ W h).comp adj).hasFDerivAt.comp_hasDerivAt t hH
  have hC := (hJ.clm_apply hh).const_smul r
  refine hC.congr_deriv ?_
  change r • (((r^2*t) • (J t).comp (H t)) ((H t).adjoint h)+J t (M.adjoint h)) = _
  simp only [smul_add,smul_apply,comp_apply,smul_smul,show r*(r^2*t)=r^3*t by ring]


end
end ColdStartV13.PhysicalHorizontalSecondFlux

#print axioms ColdStartV13.PhysicalHorizontalSecondFlux.actual_axis_second_flux
