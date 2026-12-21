import ColdStartV13.GainHessianFlow
import ColdStartV13.GainHessianForce
import ColdStartV13.GainMixedForwardClock

/-!
# Second spatial variation in the physical scaled-center coordinates

Here the state is `(x/r,W)`; coefficients of the posterior center are
`r` and `rt`. Bounding the exact affine map before applying the force
jet retains the factor `r²` in the final Hessian envelope.
-/

open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open scoped Topology NNReal
open ColdStartV13.GainHessianFlow ColdStartV13.GainActualForwardClock
open ColdStartV13.GainHessianForce ColdStartV13.GainMixedForwardClock
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GainSkewScalar ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing

namespace ColdStartV13.GainHessianAxis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance : NormedAddCommGroup (E→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((ℝ×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ ((E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)→L[ℝ](E×E)) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedAddCommGroup ((E×E)→L[ℝ](E×E)→L[ℝ]E) := ContinuousLinearMap.toNormedAddCommGroup

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def axisScaledCenter (r t : ℝ) : (E×E)→L[ℝ]E :=
  r • ContinuousLinearMap.fst ℝ E E + (r*t) • ContinuousLinearMap.snd ℝ E E

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem axisScaledCenter_norm {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    ‖axisScaledCenter (E:=E) r t‖ ≤ 2*r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  change ‖r • p.1 + (r*t) • p.2‖ ≤ 2*r*‖p‖
  have h := norm_add_le (r • p.1) ((r*t) • p.2)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,
    Real.norm_of_nonneg (mul_nonneg hr.le ht)] at h
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le p) hr.le)
    (mul_le_mul_of_nonneg_left (norm_snd_le p) (mul_nonneg hr.le ht))).trans ?_)
  have h' := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hr.le ht1) (norm_nonneg p)
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem fderiv_snd_comp (A : E×E→E×E) (p : E×E)
    (hA : ContDiff ℝ 2 A) :
    ‖fderiv ℝ (fderiv ℝ (fun p => (A p).2)) p‖ ≤ ‖fderiv ℝ (fderiv ℝ A) p‖ := by
  let S := ContinuousLinearMap.snd ℝ E E
  let K := (ContinuousLinearMap.compL ℝ (E×E) (E×E) E) S
  have hD (z : E×E) : fderiv ℝ (fun p => (A p).2) z = K (fderiv ℝ A z) := by
    have hh := S.hasFDerivAt.comp z (hA.differentiable (by norm_num) z).hasFDerivAt
    exact hh.fderiv
  rw [funext hD]
  have hA' := (hA.fderiv_right (m:=1) (by norm_num)).differentiable_one p
  have hE := K.hasFDerivAt.comp p hA'.hasFDerivAt
  change ‖fderiv ℝ (⇑K ∘ fderiv ℝ A) p‖ ≤ _
  rw [hE.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖(fderiv ℝ (fderiv ℝ A) p u v).2‖ ≤ ‖fderiv ℝ (fderiv ℝ A) p‖*‖u‖*‖v‖
  exact (norm_snd_le _).trans (((fderiv ℝ (fderiv ℝ A) p u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ A) p).le_opNorm u) (norm_nonneg _)))

set_option maxHeartbeats 1000000 in
omit [MeasurableSpace E] [BorelSpace E] in
/-- Compact-time physical two-variable lift of a scalar gain. The
bound uses the second derivative of the force at the positive residual
radii, not a bound on derivatives of the original target. -/
theorem scaled_axis_flow_hessian {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hs1 : s < 1)
    (f : ℝ→E→E) (hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)))
    (a h : ℝ≥0)
    (hF : ∀ t ∈ Icc 0 s, LipschitzWith a (f (r*Real.sqrt (1-t^2))))
    (hD : ∀ t ∈ Icc 0 s, LipschitzWith h (fderiv ℝ (f (r*Real.sqrt (1-t^2)))))
    (A : ℝ→E→E→E) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • f (r*Real.sqrt (1-t^2)) (x+(r*t) • A t x w)) (Icc 0 s) t)
    (hA₂ : ∀ t ∈ Icc 0 s, ContDiff ℝ 2 (fun p : E×E => A t p.1 p.2)) :
    ∀ t ∈ Icc 0 s, ∀ p : E×E,
      ‖fderiv ℝ (fderiv ℝ (fun p : E×E => A t (r • p.1) p.2)) p‖ ≤
        (4*r^3*(h:ℝ))*t*Real.exp (6*(a:ℝ)*r^2*t) := by
  let ν := fun t : ℝ => r*Real.sqrt (1-t^2)
  let C := axisScaledCenter (E:=E) r
  let S : E→L[ℝ](E×E) := (-r) • ContinuousLinearMap.inr ℝ E E
  let v := fun t (p : E×E) => S (f (ν t) (C t p))
  let T := Ioo (-1:ℝ) 1
  let P := T ×ˢ (Set.univ : Set (E×E))
  have hT : IsOpen T := isOpen_Ioo
  have hP : IsOpen P := hT.prod isOpen_univ
  have hRad (t : ℝ) (ht : t ∈ T) : 0 < 1-t^2 := by
    have h1 : 0 < 1-t := by linarith [ht.2]
    have h2 : 0 < 1+t := by linarith [ht.1]
    nlinarith [mul_pos h1 h2]
  have hν (t : ℝ) (ht : t ∈ T) : 0 < ν t :=
    mul_pos hr (Real.sqrt_pos.mpr (hRad t ht))
  have hνC : ContDiffOn ℝ 2 ν T := by
    have hv : ContDiffOn ℝ 2 (fun t : ℝ => 1-t^2) T :=
      (contDiff_const.sub (contDiff_id.pow 2)).contDiffOn
    exact contDiffOn_const.mul (hv.sqrt (fun t ht => (hRad t ht).ne'))
  have hC : ContDiff ℝ 2 (fun p : ℝ×(E×E) => C p.1 p.2) := by
    change ContDiff ℝ 2 (fun p : ℝ×(E×E) => r • p.2.1+(r*p.1) • p.2.2)
    fun_prop
  have hMap : MapsTo (fun p : ℝ×(E×E) => (ν p.1,C p.1 p.2)) P
      (Ioi (0:ℝ) ×ˢ (Set.univ : Set E)) := fun p hp => ⟨hν _ hp.1,mem_univ _⟩
  have hV : ContDiffOn ℝ 2 (Function.uncurry v) P := by
    have hF : ContDiff ℝ 2 (Prod.fst : ℝ×(E×E)→ℝ) := contDiff_fst
    have hm : MapsTo (Prod.fst : ℝ×(E×E)→ℝ) P T := fun p hp => hp.1
    have hPair : ContDiffOn ℝ 2 (fun p : ℝ×(E×E) => (ν p.1,C p.1 p.2)) P :=
      (hνC.comp hF.contDiffOn hm).prodMk hC.contDiffOn
    exact S.contDiff.comp_contDiffOn (hf.comp hPair hMap)
  have hTi (t : ℝ) (ht : t ∈ Icc 0 s) : t ∈ T := ⟨by linarith [ht.1],ht.2.trans_lt hs1⟩
  have hVC : ContinuousOn (Function.uncurry v) (Icc 0 s ×ˢ univ) :=
    hV.continuousOn.mono (fun p hp => ⟨hTi _ hp.1,mem_univ _⟩)
  let D := fun p : ℝ×(E×E) => (fderiv ℝ (Function.uncurry v) p).comp
    (ContinuousLinearMap.inr ℝ ℝ (E×E))
  have hDv (t : ℝ) (ht : t ∈ Icc 0 s) (p : E×E) : HasFDerivAt (v t) (D (t,p)) p := by
    have hp : (t,p) ∈ P := ⟨hTi _ ht,mem_univ _⟩
    have hv := ((hV (t,p) hp).contDiffAt (hP.mem_nhds hp)).differentiableAt (by norm_num)
    exact hv.hasFDerivAt.comp p (hasFDerivAt_prodMk_right t p)
  have hDC (t : ℝ) (ht : t ∈ Icc 0 s) (p : E×E) : ContinuousAt D (t,p) := by
    have hp : (t,p) ∈ P := ⟨hTi _ ht,mem_univ _⟩
    have hConst : ContinuousOn (fun _ : ℝ×(E×E) => ContinuousLinearMap.inr ℝ ℝ (E×E)) P :=
      continuousOn_const
    have h := (hV.continuousOn_fderiv_of_isOpen hP (by norm_num)).clm_comp hConst
    exact (h (t,p) hp).continuousAt (hP.mem_nhds hp)
  have hS : ‖S‖ ≤ r := by
    apply ContinuousLinearMap.opNorm_le_bound _ hr.le
    intro z
    have hSz : S z = ((0:E),(-r) • z) := by simp [S,Prod.smul_mk]
    rw [hSz]
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
  have hC₁ (t : ℝ) (ht : t ∈ Icc 0 s) : ‖C t‖ ≤ 2*r :=
    axisScaledCenter_norm hr ht.1 (ht.2.trans hs1.le)
  let K : ℝ≥0 := ⟨2*(a:ℝ)*r^2,by positivity⟩
  let L : ℝ≥0 := ⟨4*r^3*(h:ℝ),by positivity⟩
  have hVlip (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (v t) := by
    exact (S.lipschitzWith.comp ((hF t ht).comp (C t).lipschitzWith)).weaken (by
      apply NNReal.coe_le_coe.mp
      change ‖S‖*((a:ℝ)*‖C t‖) ≤ 2*(a:ℝ)*r^2
      have hh := mul_le_mul hS (mul_le_mul_of_nonneg_left (hC₁ t ht) a.coe_nonneg)
        (by positivity) hr.le
      exact hh.trans_eq (by ring))
  have hDrepr (t : ℝ) (ht : t ∈ Icc 0 s) (p : E×E) :
      D (t,p) = S.comp ((fderiv ℝ (f (ν t)) (C t p)).comp (C t)) := by
    have hpp : ((ν t),(C t p)) ∈ Ioi (0:ℝ) ×ˢ (univ : Set E) :=
      ⟨hν _ (hTi _ ht),mem_univ _⟩
    have hfs := ((hf _ hpp).contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hpp)).differentiableAt
      (by norm_num)
    have hft : DifferentiableAt ℝ (f (ν t)) (C t p) :=
      hfs.comp (C t p) (hasFDerivAt_prodMk_right (𝕜:=ℝ) (ν t) (C t p)).differentiableAt
    have h₁ := hft.hasFDerivAt.comp p (C t).hasFDerivAt
    exact (hDv t ht p).unique (S.hasFDerivAt.comp p h₁)
  have hDlip (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith L (fun p => D (t,p)) := by
    refine LipschitzWith.of_dist_le_mul (fun p q => ?_)
    rw [dist_eq_norm,hDrepr t ht p,hDrepr t ht q,← ContinuousLinearMap.comp_sub,
      ← ContinuousLinearMap.sub_comp]
    let U := fderiv ℝ (f (ν t)) (C t p)-fderiv ℝ (f (ν t)) (C t q)
    have hU : ‖U‖ ≤ (h:ℝ)*(2*r)*dist p q := by
      have hh := (hD t ht).dist_le_mul (C t p) (C t q)
      have hh' := (C t).lipschitzWith.dist_le_mul p q
      rw [dist_eq_norm] at hh
      have hh'' : dist (C t p) (C t q) ≤ 2*r*dist p q :=
        hh'.trans (mul_le_mul_of_nonneg_right (hC₁ t ht) dist_nonneg)
      exact hh.trans ((mul_le_mul_of_nonneg_left hh'' h.coe_nonneg).trans_eq (by ring))
    change ‖S.comp (U.comp (C t))‖ ≤ 4*r^3*(h:ℝ)*dist p q
    have h₁ := (U.opNorm_comp_le (C t)).trans (mul_le_mul hU (hC₁ t ht) (norm_nonneg _) (by positivity))
    exact (S.opNorm_comp_le _).trans ((mul_le_mul hS h₁ (norm_nonneg _) hr.le).trans_eq (by ring))
  let α := fun (p : E×E) (t : ℝ) => (p.1,A t (r • p.1) p.2)
  have hα₀ (p : E×E) : α p 0 = p := by simp [α,hA₀]
  have hα (p : E×E) (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivWithinAt (α p) (v t (α p t)) (Icc 0 s) t := by
    simpa [v,S,C,axisScaledCenter,α,ν,Prod.smul_mk] using
      (hasDerivWithinAt_const t (Icc 0 s) p.1).prodMk (hA t ht (r • p.1) p.2)
  intro t ht p
  have hαC : ContDiff ℝ 2 (fun p => α p t) := by
    have hR : ContDiff ℝ 2 (fun p : E×E => (r • p.1,p.2)) :=
      (contDiff_const.smul contDiff_fst).prodMk contDiff_snd
    exact contDiff_fst.prodMk ((hA₂ t ht).comp hR)
  have hFlow := flow_hessian_norm hs v K L hVlip hVC D hDv hDC hDlip α hα₀ hα t ht p
  have h' := fderiv_snd_comp (fun p => α p t) p hαC
  change ‖fderiv ℝ (fderiv ℝ (fun p : E×E => (α p t).2)) p‖ ≤ _
  refine h'.trans (hFlow.trans_eq ?_)
  change (4*r^3*(h:ℝ))*(t-0)*Real.exp (3*(2*(a:ℝ)*r^2)*(t-0)) = _
  rw [sub_zero,show 3*(2*(a:ℝ)*r^2)*t=6*(a:ℝ)*r^2*t by ring]


section PhysicalForce
variable {ι : Type*} [Fintype ι]
private local instance : NormedAddCommGroup (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V ι→L[ℝ]V ι) := ContinuousLinearMap.toNormedSpace

set_option maxHeartbeats 700000 in
theorem v13_forceJacobian_lipschitz {U : V ι→ℝ} {κ a ρ : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F ρ
    LipschitzWith (⟨8*a/ρ,by positivity⟩:ℝ≥0) (fderiv ℝ f) := by
  intro F f
  have hf' : ContDiffOn ℝ 2 (Function.uncurry (meanForce (gibbs F) F))
        (Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι))) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hf : ContDiff ℝ 2 f := by
    rw [← contDiffOn_univ]
    have h : ContDiff ℝ 2 (fun z : V ι => (ρ,z)) := contDiff_const.prodMk contDiff_id
    have hm : MapsTo (fun z : V ι => (ρ,z)) Set.univ (Ioi (0:ℝ) ×ˢ (Set.univ : Set (V ι))) :=
      fun _ _ => ⟨hρ,mem_univ _⟩
    have hh := hf'.comp h.contDiffOn hm
    exact hh
  apply lipschitzWith_of_nnnorm_fderiv_le (𝕜:=ℝ)
    ((hf.fderiv_right (m:=1) (by norm_num)).differentiable_one)
  intro y
  exact NNReal.coe_le_coe.mp (v13_force_hessian_norm hk ha hρ hρ₁ hU hsc hLip x₀ hmode y)


end PhysicalForce

set_option maxHeartbeats 1000000 in
/-- Actual quantitative second derivative of the gain endpoint A in the
scaled center coordinates p=(x/r,W). Only the C¹ normalization and
one-Lipschitz derivative of the original potential are required. -/
theorem v13_scaled_axis_flow_hessian {ι : Type*} [Fintype ι]
    {U : V ι→ℝ} {κ a r s : ℝ}
    (hk : 1 ≤ κ) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : V ι) (hmode : ∀ x, U x₀ ≤ U x) (hs : 0 < s) (hs1 : s < 1)
    (A : ℝ→V ι→V ι→V ι) (hA₀ : ∀ x w, A 0 x w = w)
    (hA : ∀ t ∈ Icc 0 s, ∀ x w, HasDerivWithinAt (fun u => A u x w)
      (-r • axisForce (gibbs (scaledPotential U a)) (scaledPotential U a) r x t (A t x w))
      (Icc 0 s) t) :
    ∀ t ∈ Icc 0 s, ∀ p : V ι×V ι,
      ‖fderiv ℝ (fderiv ℝ (fun p : V ι×V ι => A t (r • p.1) p.2)) p‖ ≤
        (32*a*r^2/Real.sqrt (1-s^2))*t*Real.exp (6*a*r^2*t) := by
  let F := scaledPotential U a
  let f := meanForce (gibbs F) F
  let q := fun t : ℝ => r*Real.sqrt (1-t^2)
  let R := Real.sqrt (1-s^2)
  let K : ℝ≥0 := ⟨a,ha.le⟩
  let L : ℝ≥0 := ⟨8*a/(r*R),by positivity⟩
  have hR : 0 < R := by
    apply Real.sqrt_pos.mpr
    nlinarith [mul_pos (show 0 < 1-s by linarith) (show 0 < 1+s by linarith)]
  have hq (t : ℝ) (ht : t ∈ Icc 0 s) : 0 < q t ∧ q t ≤ 1 ∧ r*R ≤ q t := by
    have he : r*R ≤ q t := by
      apply mul_le_mul_of_nonneg_left _ hr.le
      apply Real.sqrt_le_sqrt
      nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (add_nonneg hs.le ht.1)]
    exact ⟨(mul_pos hr hR).trans_le he,
      ((mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr (by nlinarith : 1-t^2 ≤ 1)) hr.le).trans_eq
        (mul_one _)).trans hr1,he⟩
  have hf : ContDiffOn ℝ 2 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set (V ι))) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 2
  have hF (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith K (f (q t)) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode _ (hq t ht).1 (hq t ht).2.1
  have hD (t : ℝ) (ht : t ∈ Icc 0 s) : LipschitzWith L (fderiv ℝ (f (q t))) :=
    (v13_forceJacobian_lipschitz hk ha (hq t ht).1 (hq t ht).2.1 hU hsc hLip x₀ hmode).weaken
      (NNReal.coe_le_coe.mp (div_le_div_of_nonneg_left (by positivity) (mul_pos hr hR) (hq t ht).2.2))
  have h2 := v13_axis_path_spatialC2 hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 A hA₀ hA
  intro t ht p
  have h := scaled_axis_flow_hessian hr hs hs1 f hf K L hF hD A hA₀ hA h2 t ht p
  refine h.trans_eq ?_
  change (4*r^3*(8*a/(r*R)))*t*Real.exp (6*a*r^2*t) = _
  rw [show 4*r^3*(8*a/(r*R)) = 32*a*r^2/R by field_simp [hr.ne',hR.ne']; ring]

end
end ColdStartV13.GainHessianAxis
