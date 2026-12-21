import ColdStartV13.InitialAxisL2Fit
import ColdStartV13.GainAngleWindow
import ColdStartV13.WeakGibbsLogSobolev

/-! The original half-time scalar axis on the original product
tape. A cutoff in the parameter extends the path without changing
any evaluation or derivative on the physical window. The exact
force profile has a common genuine L² envelope. -/
namespace ColdStartV13.InitialAxisOriginalProfile
open MeasureTheory ProbabilityTheory Set Function Filter
open ColdStartV13.InitialAxisL2Fit ColdStartV13.GainActualForwardClock
open ColdStartV13.GainActualAxisVolterra ColdStartV13.GainAngleWindow
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open scoped Topology ENNReal NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def rad (v : ℝ) : ℝ := Real.sqrt (1-(v/2)^2)

private theorem rad_cont : Continuous rad := by unfold rad; fun_prop

private theorem rad_pos_le {v : ℝ} (hv : v∈Icc (0:ℝ) 1) : 0<rad v ∧ rad v≤1 := by
  unfold rad
  exact ⟨Real.sqrt_pos.mpr (by nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)]),
    Real.sqrt_le_one.mpr (by nlinarith)⟩

abbrev Joint (E : Type*) := ℝ×(ℝ×(E×E))

omit [CompleteSpace E] in
/-- Construct a globally continuous witness for the correct actual
ordered first leg. Only the continuation outside the declared ODE
interval is clipped. -/
theorem initial_axis_witness {U : E→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    ∃ b e : ℝ, 1/2<b ∧ 0<e ∧ ∃ A : ℝ→ℝ→E→E→E,
      Continuous (fun p : Joint E => A p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (∀ θ y w,A 0 θ y w=w) ∧
      (∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
        HasDerivAt (fun v=>A v θ y w)
          (-(1:ℝ) • f (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t) := by
  intro F f
  have hf := actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hL := actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode
  obtain ⟨e,b₀,_,_,he,hb₀,A₀,hA₀C,hA₀,_,_,hD⟩ :=
    smooth_even_angle_flow_exact_window (r:=1) (s:=1/2) (by norm_num) (by norm_num)
      (by norm_num) f hf (⟨a,ha.le⟩:NNReal) hL
  let b := (b₀+1/2)/2
  have hb : 1/2<b := by dsimp [b]; linarith
  have hbb : b<b₀ := by dsimp [b]; linarith
  let cut := fun t : ℝ => (projIcc (-b) b (by linarith) t:ℝ)
  have hc : Continuous cut := continuous_subtype_val.comp continuous_projIcc
  have hrange (t : ℝ) : cut t∈Ioo (-b₀) b₀ := by
    have h := (projIcc (-b) b (by linarith) t).property
    exact ⟨by change -b₀<cut t; linarith [h.1],by change cut t<b₀; linarith [h.2]⟩
  have hcut (t : ℝ) (ht : t∈Icc (-b) b) : cut t=t :=
    congrArg Subtype.val (projIcc_of_mem (by linarith) ht)
  let A := fun t θ y w => A₀ (cut t) θ y w
  have hAC : Continuous (fun p : Joint E=>A p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    exact (hA₀C.continuousOn.comp_continuous
      ((hc.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hrange p.1,mem_univ _⟩))
  have hAz : ∀ θ y w,A 0 θ y w=w := by
    intro θ y w
    simp only [A,hcut 0 ⟨by linarith,by linarith⟩,hA₀]
  refine ⟨b,e,hb,he,A,hAC,hAz,?_⟩
  intro t ht θ hθ y w
  have ht₀ : t∈Ioo (-b₀) b₀ := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hd := hD t ht₀ θ hθ y w
  have heq : (fun v => A v θ y w)=ᶠ[𝓝 t] (fun v => A₀ v θ y w) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with v hv
    unfold A
    rw [hcut v (Ioo_subset_Icc_self hv)]
  change HasDerivAt (fun v => A v θ y w)
    (-(1:ℝ) • f (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t
  rw [show A t θ y w=A₀ t θ y w from heq.eq_of_nhds]
  exact hd.congr_of_eventuallyEq heq

omit [CompleteSpace E] in
/-- The actual force is jointly measurable on nonnegative radii.
The zero-radius off-window value is independent of the center. -/
theorem force_nonneg_radius_measurable {U : E→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    ∃ g : ℝ×E→E, Measurable g ∧ ∀ r≥0,∀ x,g (r,x)=f r x := by
  classical
  intro F f
  let I := Ioi (0:ℝ) ×ˢ (univ : Set E)
  let g := I.piecewise (uncurry f) (fun _ => f 0 0)
  have hf : ContinuousOn (uncurry f) I :=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1).continuousOn
  have hg : Measurable g := hf.measurable_piecewise continuousOn_const
    (measurableSet_Ioi.prod MeasurableSet.univ)
  refine ⟨g,hg,fun r hr x => ?_⟩
  rcases hr.eq_or_lt with hh | hh
  · subst r
    have hf₀ (x : E) : f 0 x = f 0 0 := by
      simp [f,meanForce,posterior]
    rw [hf₀ x]
    exact piecewise_eq_of_notMem I _ _ (by simp [I] : (0,x)∉I)
  · exact piecewise_eq_of_mem I _ _ (show (r,x)∈I from ⟨hh,mem_univ _⟩)

omit [CompleteSpace E] in
/-- Joint strong measurability on the unchanged physical coordinates,
not merely pointwise versions for individually selected times. -/
theorem initial_axis_joint {U : E→ℝ} {κ a : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (A : ℝ→ℝ→E→E→E)
    (hAC : Continuous (fun p : Joint E => A p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    StronglyMeasurable (uncurry (axisForceRead U a A
      (Prod.fst : E×E→E) (Prod.snd : E×E→E))) := by
  obtain ⟨g,hg,he⟩ := force_nonneg_radius_measurable hk ha hU hsc hLip x₀ hmode
  let Q := uncurry (axisForceRead U a A (Prod.fst : E×E→E) (Prod.snd : E×E→E))
  have hC : Continuous (fun p : ℝ×(E×E) => axisCenter A Prod.fst Prod.snd p.1 p.2) := by
    unfold axisCenter
    have hMap : Continuous (fun p : ℝ×(E×E) => (p.1/2,(0:ℝ),p.2)) := by fun_prop
    exact continuous_snd.fst.add ((continuous_fst.div_const 2).smul (hAC.comp hMap))
  have hq : Q = fun p => g (rad p.1,axisCenter A Prod.fst Prod.snd p.1 p.2) := by
    funext p
    exact (he (rad p.1) (Real.sqrt_nonneg _) _).symm
  change StronglyMeasurable Q
  rw [hq]
  exact (hg.comp ((rad_cont.comp continuous_fst).prodMk hC).measurable).stronglyMeasurable

private theorem volterra_bound {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q Y : ℝ→V) (x z : V) {a D : ℝ}
    (ha : 0≤a) (ha₁ : a≤1)
    (hQ : ContinuousOn Q (Icc (0:ℝ) 1))
    (hVol : ∀ y∈Icc (0:ℝ) 1, Y y=x+(y/2) • z-(y/4) • ∫ v in (0:ℝ)..y,Q v)
    (hForce : ∀ v∈Icc (0:ℝ) 1,‖Q v‖≤a*‖Y v‖+D)
    (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ‖Q v‖≤2*(D+a*(‖x‖+‖z‖/2)) := by
  obtain ⟨v₁,v₁m,hM₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0,by simp⟩ hQ.norm
  let M := ‖Q v₁‖
  have hM : 0≤M := norm_nonneg _
  have hInt (y : ℝ) (hy : y∈Icc (0:ℝ) 1) : ‖∫ v in (0:ℝ)..y,Q v‖≤M := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=M) (fun v hv => ?_)).trans ?_
    · rw [uIoc_of_le hy.1] at hv
      exact hM₁ ⟨hv.1.le,hv.2.trans hy.2⟩
    · rw [sub_zero,abs_of_nonneg hy.1]
      exact mul_le_of_le_one_right hM hy.2
  have hC (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      ‖Y y‖≤‖x‖+‖z‖/2+M/4 := by
    rw [hVol y hy]
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add (norm_add_le _ _ |>.trans ?_) ?_
    · rw [norm_smul,Real.norm_of_nonneg (by linarith [hy.1])]
      have h := mul_le_mul_of_nonneg_right (show y/2≤1/2 by linarith [hy.2]) (norm_nonneg z)
      linarith
    · rw [norm_smul,Real.norm_of_nonneg (by linarith [hy.1])]
      have h1 := mul_le_mul_of_nonneg_left (hInt y hy) (by linarith [hy.1] : 0≤y/4)
      have h2 := mul_le_mul_of_nonneg_right (show y/4≤1/4 by linarith [hy.2]) hM
      linarith
  have hCQ : M≤a*(‖x‖+‖z‖/2+M/4)+D :=
    (hForce v₁ v₁m).trans (add_le_add
      (mul_le_mul_of_nonneg_left (hC v₁ v₁m) ha) le_rfl)
  have hM' : M≤2*(D+a*(‖x‖+‖z‖/2)) := by
    nlinarith only [hCQ,mul_le_mul_of_nonneg_right ha₁ hM,hM]
  exact (hM₁ hv).trans hM'

set_option maxHeartbeats 280000 in
omit [CompleteSpace E] in
private theorem axis_row_eq {U : E→ℝ} {κ a b e : ℝ} (hk : 1≤κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E) (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t)
    (p : E×E) (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
    let Q := axisForceRead U a A (Prod.fst : E×E→E) (Prod.snd : E×E→E)
    axisCenter A Prod.fst Prod.snd y p =
      p.1+(y/2) • p.2-(y/4) • ∫ v in (0:ℝ)..y,Q v p := by
  intro Q
  have hA := actual_forward_axis_center_volterra hk ha (r:=1) (by norm_num)
    hU hsc hLip x₀ hmode (s:=1/2) (by norm_num) (by norm_num) hb he
    A hA₀ hDt p.1 p.2 y hy
  simp only [one_mul] at hA
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hy.1] at hA
  have hmul (t : ℝ) : (1/2:ℝ)*t=t/2 := by ring
  simp only [hmul] at hA
  change axisCenter A Prod.fst Prod.snd y p - _ =
    (-(1/2:ℝ)^2*y) • ∫ v in (0:ℝ)..y,Q v p at hA
  rw [show -(1/2:ℝ)^2*y= -(y/4) by ring,neg_smul] at hA
  exact (sub_eq_iff_eq_add.mp hA).trans (by abel)

set_option maxHeartbeats 280000 in
omit [CompleteSpace E] in
/-- The pointwise force path has a uniform affine envelope in center
and Gaussian tape. The proof uses its genuine scalar Volterra row
with r=1 and c=1/2. -/
theorem axis_envelope {U : E→ℝ} {κ a b e : ℝ} (hk : 1≤κ) (ha : 0<a) (ha₁ : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hb : 1/2<b) (he : 0<e)
    (A : ℝ→ℝ→E→E→E)
    (hAC : Continuous (fun p : Joint E => A p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hA₀ : ∀ θ y w,A 0 θ y w=w)
    (hDt : ∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
      HasDerivAt (fun v=>A v θ y w)
       (-(1:ℝ) • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t) :
    let Q := axisForceRead U a A (Prod.fst : E×E→E) (Prod.snd : E×E→E)
    (∀ p,ContinuousOn (fun v => Q v p) (Icc (0:ℝ) 1)) ∧
      ∃ D : ℝ, 0≤D ∧ ∀ v∈Icc (0:ℝ) 1,∀ (p : E×E),
        ‖Q v p‖≤2*(D+a*(‖p.1‖+‖p.2‖/2)) := by
  intro Q
  let F := scaledPotential U a
  let f := meanForce (gibbs F) F
  have hfc : ContinuousOn (uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    (actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1).continuousOn
  have hw (p : E×E) : Continuous (fun v => axisCenter A Prod.fst Prod.snd v p) := by
    unfold axisCenter
    have hMap : Continuous (fun v : ℝ=> (v/2,(0:ℝ),p)) := by fun_prop
    exact continuous_const.add ((continuous_id.div_const 2).smul (hAC.comp hMap))
  have hQ (p : E×E) : ContinuousOn (fun v => Q v p) (Icc (0:ℝ) 1) := by
    change ContinuousOn (uncurry f ∘ fun v => (rad v,axisCenter A Prod.fst Prod.snd v p)) _
    exact hfc.comp (rad_cont.prodMk (hw p)).continuousOn
      (fun v hv => ⟨(rad_pos_le hv).1,mem_univ _⟩)
  let N := fun v => ‖f (rad v) 0‖
  have hN : ContinuousOn N (Icc (0:ℝ) 1) := by
    have hNA : ContinuousOn (uncurry f ∘ fun v => (rad v,(0:E))) (Icc (0:ℝ) 1) :=
      hfc.comp (rad_cont.prodMk continuous_const).continuousOn
        (fun _ hv => ⟨(rad_pos_le hv).1,mem_univ _⟩)
    exact hNA.norm
  have hNonempty : (Icc (0:ℝ) 1).Nonempty := ⟨0,by simp⟩
  obtain ⟨v₀,v₀m,hN₀⟩ := isCompact_Icc.exists_isMaxOn hNonempty hN
  let D := N v₀
  have hD : 0≤D := norm_nonneg _
  refine ⟨hQ,⟨D,hD,fun v hv p => ?_⟩⟩
  have ht (y : ℝ) (hy : y∈Icc (0:ℝ) 1) :
      axisCenter A Prod.fst Prod.snd y p =
        p.1+(y/2) • p.2-(y/4) • ∫ v in (0:ℝ)..y,Q v p :=
    axis_row_eq hk ha hU hsc hLip x₀ hmode hb he A hA₀ hDt p y hy
  apply volterra_bound (fun v=>Q v p) (fun v=>axisCenter A Prod.fst Prod.snd v p)
    p.1 p.2 ha.le ha₁ (hQ p) ht (fun t ht => ?_) v hv
  let Y := axisCenter A Prod.fst Prod.snd t p
  change ‖f (rad t) Y‖≤a*‖Y‖+D
  have hL := (actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode
    (rad t) (rad_pos_le ht).1 (rad_pos_le ht).2).norm_sub_le Y 0
  rw [sub_zero] at hL
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hL (hN₀ ht))

open private ColdStartV13.WeakGibbsLogSobolev.integral_sq_norm_eq_Lp_two from ColdStartV13.WeakGibbsLogSobolev

section Continuity

variable {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F]
  {H : Measure Ω}
local instance : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

/-- A common L² envelope upgrades ordinary continuity along each
original tape to continuity of the representatives in true L². -/
theorem continuousOn_l2_of_path_envelope (P : ℝ→Lp F 2 H)
    (Q : ℝ→Ω→F) (B : Ω→ℝ) (hB : MemLp B 2 H)
    (hStrong : ∀ v,AEStronglyMeasurable (Q v) H)
    (hReal : ∀ p,ContinuousOn (fun v => Q v p) (Icc (0:ℝ) 1))
    (hBd : ∀ v∈Icc (0:ℝ) 1,∀ p,‖Q v p‖≤B p)
    (hRep : ∀ v∈Icc (0:ℝ) 1,⇑(P v)=ᵐ[H] Q v) :
    ContinuousOn P (Icc (0:ℝ) 1) := by
  intro v hv
  rw [ContinuousWithinAt,tendsto_iff_norm_sub_tendsto_zero]
  let D := fun u p => ‖Q u p-Q v p‖^2
  have hDom : Integrable (fun p => (2*B p)^2) H := by
    have hm := hB.const_smul (2:ℝ)
    have hh := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    change Integrable (fun p => ‖(2:ℝ) • B p‖^2) H at hh
    simpa only [Real.norm_eq_abs,sq_abs,smul_eq_mul] using hh
  have hEm : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] v, u ∈ Icc (0:ℝ) 1 := self_mem_nhdsWithin
  have hDom' : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] v, ∀ᵐ p ∂H, ‖D u p‖≤(2*B p)^2 := by
    filter_upwards [hEm] with u hu
    exact Eventually.of_forall (fun p => by
      rw [show D u p=‖Q u p-Q v p‖^2 from rfl,Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [two_mul] using (norm_sub_le (Q u p) (Q v p)).trans
        (add_le_add (hBd u hu p) (hBd v hv p)))
  have hQ : ∀ᵐ p ∂H,Tendsto (fun u => D u p) (𝓝[Icc (0:ℝ) 1] v) (𝓝 (0:ℝ)) :=
    Eventually.of_forall fun p => by
      simpa only [D,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        (((hReal p v hv).tendsto.sub (tendsto_const_nhds (x:=Q v p))).norm.pow 2)
  have hL := tendsto_integral_filter_of_dominated_convergence (μ:=H)
    (fun p => (2*B p)^2)
    (Eventually.of_forall (fun u => ((hStrong u).sub (hStrong v)).norm.pow 2))
    hDom' hDom hQ
  simp only [integral_zero] at hL
  have hEq : ∀ᶠ u in 𝓝[Icc (0:ℝ) 1] v, (∫ p,D u p ∂H)=‖P u-P v‖^2 := by
    filter_upwards [hEm] with u hu
    have hm := ColdStartV13.WeakGibbsLogSobolev.integral_sq_norm_eq_Lp_two (Lp.memLp (P u-P v))
    have hx : (Lp.memLp (P u-P v)).toLp (⇑(P u-P v))=P u-P v := Lp.toLp_coeFn _ _
    rw [hx] at hm
    rw [← hm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (P u) (P v),hRep u hu,hRep v hv] with p hpu hp hv
    change ‖Q u p-Q v p‖^2=‖(P u-P v) p‖^2
    rw [hpu]
    change _=‖P u p-P v p‖^2
    rw [hp,hv]
  have hh := hL.congr' hEq
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp hh
  simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using ht

end Continuity

/-- Canonical L² representatives on the actual independent Gaussian
root tape, for every physical time; no tail truncation or auxiliary law. -/
theorem original_axis_memLp {U : E→ℝ} {a : ℝ}
    (m : Measure E) [IsProbabilityMeasure m] (hm : MemLp (id : E→E) 2 m)
    (_ha : 0≤a) (A : ℝ→ℝ→E→E→E) (D : ℝ) (_hD : 0≤D)
    (hMeas : StronglyMeasurable (uncurry (axisForceRead U a A
      (Prod.fst : E×E→E) (Prod.snd : E×E→E))))
    (hQ : ∀ (p : E×E),ContinuousOn (fun v => axisForceRead U a A Prod.fst Prod.snd v p) (Icc (0:ℝ) 1))
    (hB : ∀ v∈Icc (0:ℝ) 1,∀ (p : E×E),
      ‖axisForceRead U a A Prod.fst Prod.snd v p‖≤2*(D+a*(‖p.1‖+‖p.2‖/2))) :
    ∃ P : ℝ→Lp E 2 (m.prod (stdGaussian E)),ContinuousOn P (Icc (0:ℝ) 1) ∧
      ∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[m.prod (stdGaussian E)]
        axisForceRead U a A Prod.fst Prod.snd v := by
  classical
  let H := m.prod (stdGaussian E)
  let Q := axisForceRead U a A (Prod.fst : E×E→E) (Prod.snd : E×E→E)
  let B := fun p : E×E => 2*(D+a*(‖p.1‖+‖p.2‖/2))
  have hX : MemLp (Prod.fst : E×E→E) 2 H := hm.comp_fst _
  have hG : MemLp (Prod.snd : E×E→E) 2 H := IsGaussian.memLp_two_id.comp_snd _
  have hB₀ : MemLp B 2 H := by
    have h' := ((memLp_const (μ:=H) (p:=2) D).add
      ((hX.norm.add (hG.norm.const_smul ((2:ℝ)⁻¹))).const_smul a)).const_smul (2:ℝ)
    change MemLp (fun p : E×E => (2:ℝ) • (D+a • (‖p.1‖+(2:ℝ)⁻¹ • ‖p.2‖))) 2 H at h'
    simpa only [B,smul_eq_mul,div_eq_mul_inv,mul_comm ((2:ℝ)⁻¹)] using h'
  have hMem (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : MemLp (Q v) 2 H :=
    hB₀.mono ((hMeas.comp_measurable (by fun_prop : Measurable (fun p : E×E => (v,p)))).aestronglyMeasurable)
      (Eventually.of_forall fun p => (hB v hv p).trans (le_abs_self _))
  let P := fun v => if hv : v∈Icc (0:ℝ) 1 then (hMem v hv).toLp (Q v) else 0
  have hRep (v : ℝ) (hv : v∈Icc (0:ℝ) 1) : ⇑(P v)=ᵐ[H] Q v := by
    simpa only [P,dite_eq_left hv] using (hMem v hv).coeFn_toLp
  refine ⟨P,continuousOn_l2_of_path_envelope P Q B hB₀ ?_ hQ hB hRep,hRep⟩
  intro v
  exact (hMeas.comp_measurable (by fun_prop : Measurable (fun p : E×E => (v,p)))).aestronglyMeasurable

/-- Select the actual scalar witness and all base data for the
scheduled initial estimate on m×γ. Only its higher parameter
derivatives are not supplied by this theorem. -/
theorem actual_initial_gaussian_profile {U : E→ℝ} {κ a : ℝ}
    (hk : 1≤κ) (ha : 0<a) (ha₁ : a≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x)
    (m : Measure E) [IsProbabilityMeasure m] (hm : MemLp (id : E→E) 2 m) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let H := m.prod (stdGaussian E)
    ∃ b e : ℝ, 1/2<b ∧ 0<e ∧ ∃ A : ℝ→ℝ→E→E→E, ∃ P : ℝ→Lp E 2 H,
      (∀ θ y w,A 0 θ y w=w) ∧
      (∀ t∈Ioo (-b) b,∀ θ,|θ|≤e → ∀ y w,
        HasDerivAt (fun v=>A v θ y w)
          (-(1:ℝ) • f (1*Real.sqrt (1-t^2-θ^2)) (y+(1*t) • A t θ y w)) t) ∧
      StronglyMeasurable (uncurry (axisForceRead U a A
        (Prod.fst : E×E→E) (Prod.snd : E×E→E))) ∧
      ContinuousOn P (Icc (0:ℝ) 1) ∧
      (∀ v∈Icc (0:ℝ) 1, ⇑(P v)=ᵐ[H] axisForceRead U a A Prod.fst Prod.snd v) := by
  intro F f H
  obtain ⟨b,e,hb,he,A,hAC,hA₀,hDt⟩ := initial_axis_witness hk ha hU hsc hLip x₀ hmode
  have hMeas := initial_axis_joint hk ha hU hsc hLip x₀ hmode A hAC
  obtain ⟨hQ,D,hD,hBound⟩ := axis_envelope hk ha ha₁ hU hsc hLip x₀ hmode hb he A hAC hA₀ hDt
  obtain ⟨P,hPC,hRep⟩ := original_axis_memLp m hm ha.le A D hD hMeas hQ hBound
  exact ⟨b,e,hb,he,A,P,hA₀,hDt,hMeas,hPC,hRep⟩

end
end ColdStartV13.InitialAxisOriginalProfile

#print axioms ColdStartV13.InitialAxisOriginalProfile.initial_axis_witness
#print axioms ColdStartV13.InitialAxisOriginalProfile.initial_axis_joint
#print axioms ColdStartV13.InitialAxisOriginalProfile.axis_envelope
#print axioms ColdStartV13.InitialAxisOriginalProfile.original_axis_memLp
#print axioms ColdStartV13.InitialAxisOriginalProfile.actual_initial_gaussian_profile
