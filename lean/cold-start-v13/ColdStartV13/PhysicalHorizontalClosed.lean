import ColdStartV13.PhysicalHorizontalRMS
import ColdStartV13.VisitGradeAll
import ColdStartV13.GaussianHilbertSchmidt
import ColdStartV13.HorizontalConditionalScale

/-! Closed-chart compatibility of the actual scalar horizontal source on
its original Gaussian row. This is the first derivative, not a top-order
interpolation certificate. -/
namespace ColdStartV13.PhysicalHorizontalClosed

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.GainActualForwardClock
open ColdStartV13.GainSkewScalar ColdStartV13.GainForwardClock
open ColdStartV13.PhysicalHorizontalAdjoint ColdStartV13.PhysicalHorizontalRMS
open ColdStartV13.VisitGrid ColdStartV13.VisitCoefficients ColdStartV13.VisitGradeAll ColdStartV13.VisitShift
open ColdStartV13.HorizontalConditionalScale
open private gaussian_inner_sq from ColdStartV13.GaussianHilbertSchmidt
open scoped NNReal ContDiff Topology
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "W" => V ι

omit [DecidableEq ι] in
set_option maxHeartbeats 600000 in
private theorem original_axis_zero {U : W→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s)
    (A : W×W→ℝ→W)
    (hA : ∀ p,A p 0=p.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A p)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r p.1 t (A p t))
      (Icc 0 s) t)
    (x h : W) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let H := fderiv ℝ (f r) x
    let d := (innerSL ℝ h).comp (r • H)
    (∀ w, HasDerivWithinAt (fun u=>inner ℝ (axisForce (gibbs F) F r x u (A (x,w) u)) h)
      (d w) (Icc 0 s) 0) ∧ MemLp d 2 (gaussian ι) ∧
    (∫ w,(d w)^2 ∂gaussian ι)≤(r*a)^2*‖h‖^2 := by
  intro F f H d
  let P := Ioi (0:ℝ) ×ˢ (univ : Set W)
  let C := fun u : ℝ => r*Real.sqrt (1-u^2)
  have h0 : (0:ℝ)∈Icc 0 s := left_mem_Icc.mpr hs.le
  have hPt : (r,x)∈P := ⟨hr,mem_univ _⟩
  have hF : ContDiffOn ℝ 1 (Function.uncurry f) P :=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1).of_le (by simp)
  have hF₁ : ContDiffAt ℝ 1 (Function.uncurry f) (r,x) :=
    (hF (r,x) hPt).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hPt)
  have hF' : HasFDerivAt (Function.uncurry f) (fderiv ℝ (Function.uncurry f) (r,x)) (r,x) :=
    (hF₁.differentiableAt one_ne_zero).hasFDerivAt
  have hdSpace (w : W) : fderiv ℝ (Function.uncurry f) (r,x) (0,w) = H w := by
    have hpart : HasFDerivAt (fun z : W=>(r,z))
        ((0 : W→L[ℝ]ℝ).prod (ContinuousLinearMap.id ℝ W)) x :=
      (hasFDerivAt_const r x).prodMk (hasFDerivAt_id x)
    have hh := (hF'.comp x hpart).fderiv
    exact (congrArg (fun L : W→L[ℝ]W=>L w) hh).symm
  have hC : HasDerivAt C 0 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).pow 2).const_sub 1
    have hh := (h.sqrt (by norm_num)).const_mul r
    simpa [C] using hh
  refine ⟨?_,?_,?_⟩
  · intro w
    let B := fun u : ℝ=>x+(r*u) • A (x,w) u
    have hA₀ := (hA (x,w)).1
    have hA' := (hA (x,w)).2 0 h0
    have hB : HasDerivWithinAt B (r • w) (Icc 0 s) 0 := by
      have hd := ((((hasDerivAt_id (0:ℝ)).const_mul r).hasDerivWithinAt (s:=Icc 0 s)).smul hA').const_add x
      simpa only [B,id_eq,mul_zero,zero_smul,add_zero,zero_add,mul_one,hA₀,Pi.smul_apply'] using hd
    have hBC : HasDerivWithinAt (fun u=>(C u,B u)) (0,r • w) (Icc 0 s) 0 :=
      hC.hasDerivWithinAt.prodMk hB
    have hBC0 : (C 0,B 0)=(r,x) := by simp [C,B]
    have hq := hF'.comp_hasDerivWithinAt_of_eq 0 hBC hBC0.symm
    rw [hdSpace] at hq
    have hq' := (innerSL ℝ h).hasFDerivAt.comp_hasDerivWithinAt 0 hq
    have hh := hq'.congr_of_mem (s:=Icc 0 s)
      (fun u _=> real_inner_comm h (axisForce (gibbs F) F r x u (A (x,w) u))) h0
    simpa only [d,comp_apply,smul_apply,map_smul] using hh
  · rw [gaussian_eq_stdGaussian]
    exact d.comp_memLp' (IsGaussian.memLp_two_id : MemLp (id : W→W) 2 (stdGaussian W))
  · let z := (toDual ℝ W).symm d
    have he (w : W) : d w=inner ℝ z w := toDual_symm_apply.symm
    have hz : ‖z‖ = ‖d‖ := (toDual ℝ W).symm.norm_map d
    have hHN : ‖H‖≤a := by
      exact norm_fderiv_le_of_lipschitz ℝ (actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode r hr hr1)
    have hdN : ‖d‖≤(r*a)*‖h‖ := by
      have hi := (innerSL ℝ h).opNorm_comp_le (r • H)
      rw [innerSL_apply_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at hi
      exact hi.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHN hr.le)
          (norm_nonneg h)).trans_eq (by ring))
    rw [gaussian_eq_stdGaussian]
    simp_rw [he,gaussian_inner_sq,hz]
    exact (pow_le_pow_left₀ (norm_nonneg _) hdN 2).trans_eq (by ring)

private theorem graded_square_price {a r L s t g : ℝ}
    (ha : 0<a) (hr : 0<r) (hL : 0≤L) (ht : 0≤t) (hts : t≤s) (hs : s<1)
    (hg : |g|≤2*L*(1-t)) :
    let R := Real.sqrt (1-t^2)
    let G := Real.exp (a*r^2*t)
    let B := Real.exp (a*r^2*s)
    g^2*((r*G*a)^2+2*r^2*(G^4*(512*a*r^2*t/R)^2*a^2+G^2*(8*a*t*G/R)^2))
      ≤ (2*L)^2*((r*B*a)^2+2*r^2*(B^4*(512*a*r^2)^2*a^2+B^4*(8*a)^2)) := by
  intro R G B
  have hlt := hts.trans_lt hs
  have hD : 0<1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hlt) (show 0<1+t by linarith)]
  have hR : 0<R := Real.sqrt_pos.mpr hD
  have hR2 : R^2=1-t^2 := Real.sq_sqrt hD.le
  have hQ : 1-t≤R := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hlt.le) hR.le).mp
    rw [hR2]
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hlt.le)]
  have hbt : |g|≤2*L := hg.trans (by nlinarith [mul_nonneg hL ht])
  have hgr : |g*t/R|≤2*L := by
    rw [abs_div,abs_mul,abs_of_nonneg ht,abs_of_pos hR]
    apply (div_le_iff₀ hR).mpr
    exact (mul_le_of_le_one_right (abs_nonneg _) hlt.le).trans
      (hg.trans (mul_le_mul_of_nonneg_left hQ (by positivity)))
  have hg' : g^2 ≤ (2*L)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hbt 2
  have hgr' : (g*t/R)^2 ≤ (2*L)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hgr 2
  have hG : G≤B := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hts (by positivity))
  have hG0 : 0<G := Real.exp_pos _
  have hB0 : 0<B := Real.exp_pos _
  calc
    _ = g^2*(r*G*a)^2 + 2*r^2*((g*t/R)^2*(G^4*(512*a*r^2)^2*a^2)+(g*t/R)^2*(G^4*(8*a)^2)) := by ring
    _ ≤ (2*L)^2*(r*B*a)^2+2*r^2*((2*L)^2*(B^4*(512*a*r^2)^2*a^2)+(2*L)^2*(B^4*(8*a)^2)) := by
      gcongr
    _ = _ := by ring

set_option maxHeartbeats 950000 in
/-- The positive-gain RMS estimate extends to the actual grade chart,
including t=0 and the final endpoint. The latter lies in the interior
of the physical gain chart; only the graded derivative is within-Icc.
The relative derivative of the grade cancels the radius denominators. -/
theorem actual_graded_horizontal_first_rms {U : W→ℝ} {κ a r s R₀ L : ℝ} {p : ℕ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : W) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (hSmall : a*(r*s)^2≤1/8) (hT : endpoint R₀<s)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p R₀≤L) (hαH : alpha p R₀≤1/2)
    (A : W×W→ℝ→W)
    (hA : ∀ q,A q 0=q.2 ∧ ∀ t∈Icc 0 s,HasDerivWithinAt (A q)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r q.1 t (A q t))
      (Icc 0 s) t)
    (x h : W) {v : ℝ} (hv : v∈Icc (0:ℝ) 1) :
    let F := scaledPotential U a
    let B := Real.exp (a*r^2*s)
    let q := fun u (w : W) => inner ℝ
      (axisForce (gibbs F) F r x (time p R₀ u) (A (x,w) (time p R₀ u))) h
    ∃ d : W→ℝ, (∀ w,HasDerivWithinAt (fun u=>q u w) (d w) (Icc (0:ℝ) 1) v) ∧
      MemLp d 2 (gaussian ι) ∧
      (∫ w,(d w)^2 ∂gaussian ι)≤
        (2*L)^2*((r*B*a)^2+2*r^2*(B^4*(512*a*r^2)^2*a^2+B^4*(8*a)^2))*‖h‖^2 := by
  intro F B q
  let f := meanForce (gibbs F) F
  let t := time p R₀ v
  let g := gradeWeight p R₀ v
  let R := Real.sqrt (1-t^2)
  let G := Real.exp (a*r^2*t)
  let C := 512*a*r^2*t/R
  let E := 8*a*t*G/R
  let Q := fun z (w : W)=>inner ℝ (axisForce (gibbs F) F r x z (A (x,w) z)) h
  have hTo : MapsTo (time p R₀) (Icc (0:ℝ) 1) (Icc 0 s) := fun u hu=>
    ⟨(time_bounds p R₀ hu.1 hu.2).1,(time_bounds p R₀ hu.1 hu.2).2.trans hT.le⟩
  have ht : t∈Ico 0 s := ⟨(hTo hv).1,(time_bounds p R₀ hv.1 hv.2).2.trans_lt hT⟩
  have hL : 0≤L := (mul_nonneg (by positivity) (alpha_bounds p R₀).1).trans hα
  have hg : |g|≤2*L*(1-t) := by
    have h := grade_iterated_bound (j:=1) (by decide) hv hα hαH
    rw [iteratedDeriv_one,(grade_deriv p R₀ v).deriv,pow_one] at h
    exact h
  have hXV : ∃ d : W→ℝ, (∀ w,HasDerivWithinAt (fun u=>Q u w) (d w) (Icc 0 s) t) ∧
      MemLp d 2 (gaussian ι) ∧
      (∫ w,(d w)^2 ∂gaussian ι)≤((r*G*a)^2+2*r^2*(G^4*C^2*a^2+G^2*E^2))*‖h‖^2 := by
    rcases ht.1.eq_or_lt with ht₀ | htpos
    · let d := (innerSL ℝ h).comp (r • fderiv ℝ (f r) x)
      obtain ⟨hd,hm,hi⟩ := original_axis_zero hk ha hr hr1 hU hsc hLip x₀ hmode hs A hA x h
      exact ⟨d,fun w=>by simpa only [← ht₀] using hd w,hm,
        by simpa [d,G,C,E,R,← ht₀] using hi⟩
    · let d := fun w=>deriv (fun u=>Q u w) t
      have htI : t∈Ioo 0 s := ⟨htpos,ht.2⟩
      obtain ⟨hm,hi⟩ := actual_axis_force_first_rms hk ha hr hr1 hU hsc hLip x₀ hmode
        hs hs1 hSmall A hA x h t htI
      let aN : ℝ≥0 := ⟨a,ha.le⟩
      have hK (u : ℝ) (hu : 0<u) (hur : u≤r) : LipschitzWith aN (f u) :=
        actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode u hu (hur.trans hr1)
      obtain ⟨A₁,hA₁,_,_,hD⟩ := actual_scalar_gain_pointwise hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 x
      refine ⟨d,fun w=>?_,hm,hi⟩
      have he : (fun u=>Q u w)=ᶠ[𝓝 t]
          (fun u=>inner ℝ (axisForce (gibbs F) F r x u (A₁ (x,w) u)) h) := by
        filter_upwards [isOpen_Ioo.mem_nhds htI] with u hu
        change inner ℝ (axisForce (gibbs F) F r x u (A (x,w) u)) h=_
        rw [axis_paths_agree A A₁ f hr hs hs1 aN hK hA hA₁ (x,w) u (Ioo_subset_Icc_self hu)]
      have hd' := (hD t htI w h).congr_of_eventuallyEq he
      exact (hd'.congr_deriv hd'.deriv.symm).hasDerivWithinAt
  obtain ⟨d,hd,hm,hi⟩ := hXV
  refine ⟨fun w=>g*d w,fun w=>?_,hm.const_mul g,?_⟩
  · simpa only [Function.comp_def,smul_eq_mul] using
      (hd w).scomp v (grade_deriv p R₀ v).hasDerivWithinAt hTo
  calc
    _ = g^2 * ∫ w,(d w)^2 ∂gaussian ι := by simp_rw [mul_pow,integral_const_mul]
    _ ≤ g^2 * (((r*G*a)^2+2*r^2*(G^4*C^2*a^2+G^2*E^2))*‖h‖^2) :=
      mul_le_mul_of_nonneg_left hi (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (graded_square_price ha hr hL ht.1 ht.2.le hs1 hg)
        (sq_nonneg _)


/-- All exact scalar Taylor coefficients used by the genuine horizontal
axis after conditioning on the first angular observation. At the fixed
base parameter v the denominator is held frozen, as in Appendix A.
The same bound applies on every prefix; j counts differentiations of
the graded tangent, not of the force. -/
theorem actual_graded_horizontal_tangent_jets {p j : ℕ} {R₀ L θ v ℓ : ℝ}
    (hv : v∈Icc (0:ℝ) 1) (hℓ : ℓ∈Icc (0:ℝ) 1)
    (hGeom : Geometry R₀ L (time p R₀ v) θ)
    (hα : (↑(2^p:ℕ):ℝ)*alpha p R₀≤L) (hαH : alpha p R₀≤1/2) :
    let c := Real.sqrt (1-θ^2)
    let ρ := Real.sqrt (1-(time p R₀ v/c)^2)
    let g := fun u=>gradeWeight p R₀ u/c
    let h := fun u=>ℓ*g u
    0<ρ ∧
      |iteratedDeriv j (fun u=>h u/ρ^2) v|≤2*(2*L)^(j+1) ∧
      |iteratedDeriv j h v|≤2*(2*L)^(j+1) ∧
      |iteratedDeriv j g v|≤2*(2*L)^(j+1) := by
  intro c ρ g h
  have hcG := conditioned_horizontal_scale (r:=1) hGeom
  have hc : 0<c := hcG.1
  have hρ : 0<ρ := hcG.2.2.2.2.1
  have hρ1 : ρ≤1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (time p R₀ v/c)])
  have hL : 0≤L := (mul_nonneg (by positivity) (alpha_bounds p R₀).1).trans hα
  let D := 2*(2*L)^(j+1)
  have hD : 0≤D := by positivity
  let b := fun u=>time p R₀ u/c
  have hgb : g=deriv b := by
    funext u
    exact ((grade_deriv p R₀ u).div_const c).deriv.symm
  have hg (u : ℝ) : iteratedDeriv j g u=iteratedDeriv (j+1) (time p R₀) u/c := by
    rw [hgb,← iteratedDeriv_succ']
    exact iteratedDeriv_div_const (n:=j+1) (time p R₀) c
  have hNormG : |iteratedDeriv j g v|/ρ^2≤D := by
    rw [hg]
    exact hcG.2.2.2.2.2.2.2.2.2 (by positivity)
      (grade_iterated_bound (j:=j+1) (by omega) hv hα hαH)
  have hJetH : iteratedDeriv j h v=ℓ*iteratedDeriv j g v := by
    exact iteratedDeriv_const_mul_field (n:=j) ℓ g
  have hN : |iteratedDeriv j g v|≤D := by
    have h0 : 0<ρ^2 := by positivity
    exact ((div_le_iff₀ h0).mp hNormG).trans
      (mul_le_of_le_one_right hD ((pow_le_pow_left₀ hρ.le hρ1 2).trans_eq (by simp)))
  refine ⟨hρ,?_,?_,hN⟩
  · have hh : iteratedDeriv j (fun u=>h u/ρ^2) v=iteratedDeriv j h v/ρ^2 :=
      iteratedDeriv_div_const (n:=j) h (ρ^2)
    rw [hh,hJetH,abs_div,abs_mul,abs_of_nonneg hℓ.1,abs_of_nonneg (sq_nonneg ρ),mul_div_assoc]
    exact (mul_le_of_le_one_left (by positivity) hℓ.2).trans hNormG
  · rw [hJetH,abs_mul,abs_of_nonneg hℓ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hℓ.2).trans hN


end
end ColdStartV13.PhysicalHorizontalClosed

#print axioms ColdStartV13.PhysicalHorizontalClosed.actual_graded_horizontal_first_rms

#print axioms ColdStartV13.PhysicalHorizontalClosed.actual_graded_horizontal_tangent_jets
