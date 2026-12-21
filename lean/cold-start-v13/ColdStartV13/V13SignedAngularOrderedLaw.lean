import ColdStartV13.V13SignedAngularOrderedLift

/-! Exact observation law on the signed ordered path, with shared
Gaussian input across the vertical-horizontal joint. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology
open ColdStartV13.GainPath ColdStartV13.GainFlow ColdStartV13.GainBackward
open ColdStartV13.GainWeakTime ColdStartV13.GainFieldLipschitz
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution
open ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing
open ColdStartV13.GaussianSobolev ColdStartV13.ImplicitRowVolterra
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.RegSpaceForceIdentity

open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal

namespace ColdStartV13.SignedAngularOrderedLaw

noncomputable section

section Leg

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option maxHeartbeats 550000 in
/-- A compact gain leg may start at a nonzero observation. The transfer
maps the actual conditional marginal at its starting gain, not a freshly
restarted Gaussian. Uniform Lipschitzness is only used for uniqueness. -/
theorem leg_law {U:E→ℝ} {κ a r : ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E)
    (G:ℝ→Gain) (hG:ContDiff ℝ 1 G)
    {l b:ℝ} (hlb:l<b) (hg:∀u∈Icc l b,G u∈disk) :
    let F:=scaledPotential U a
    let μ:=gibbs F
    let ν:=fun u=>(pairObservationJoint μ x r (G u).1 (G u).2).fst
    let v:=actualVelocity μ F r x G
    ∃ K:NNReal, LipschitzWith K (v l) ∧
      (∀u∈Icc l b,LipschitzWith K (v u)) ∧
      ∃ L:(E×E)→ℝ→E×E,
        (∀z,L z l=z) ∧
        (∀z u,u∈Icc l b → HasDerivWithinAt (L z) (v u (L z u)) (Icc l b) u) ∧
        (∀u∈Icc l b,Continuous (fun z=>L z u)) ∧
        ∀u∈Icc l b,Measure.map (fun z=>L z u) (ν l)=ν u := by
  intro F μ ν v
  have h₀ : l∈Icc l b := left_mem_Icc.mpr hlb.le
  have h₁ : b∈Icc l b := right_mem_Icc.mpr hlb.le
  obtain ⟨δ₀,hδ₀,hb₀⟩ := Metric.mem_nhds_iff.mp
    (hG.continuous.continuousAt (disk_open.mem_nhds (hg l h₀)))
  obtain ⟨δ₁,hδ₁,hb₁⟩ := Metric.mem_nhds_iff.mp
    (hG.continuous.continuousAt (disk_open.mem_nhds (hg b h₁)))
  let l' := l-δ₀/2
  let b' := b+δ₁/2
  have hl' : l' < l := by dsimp [l']; linarith
  have hb' : b < b' := by dsimp [b']; linarith
  have hsub (u:ℝ) (hu:u∈Icc l b) : u∈Ioo l' b' :=
    ⟨hl'.trans_le hu.1,hu.2.trans_lt hb'⟩
  have hg' (u:ℝ) (hu:u∈Icc l' b') : G u∈disk := by
    have hlu := hu.1
    have hub := hu.2
    by_cases he:u<l
    · apply hb₀
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr he.le)]
      dsimp [l'] at hlu
      linarith
    · by_cases hf:b<u
      · apply hb₁
        rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hf.le)]
        dsimp [b'] at hub
        linarith
      · exact hg u ⟨le_of_not_gt he,le_of_not_gt hf⟩
  obtain ⟨e,he,hm⟩ := v13_gain_law_transport hk ha hr hr1 hU hsc hLip x₀ hmode x G hG
    (hl'.trans (hlb.trans hb')) hg'
  let L : (E×E)→ℝ→E×E := fun z u=>e u ((e l).symm z)
  have hL₀ (z:E×E) : L z l=z := (e l).apply_symm_apply z
  have hLD (z:E×E) (u:ℝ) (hu:u∈Icc l b) :
      HasDerivWithinAt (L z) (v u (L z u)) (Icc l b) u :=
    (he u (hsub u hu) ((e l).symm z)).hasDerivWithinAt
  have hDg : Continuous (deriv G) := by
    have hh := (contDiff_one_iff_fderiv.mp hG).2
    simpa only [fderiv_apply_one_eq_deriv] using hh.clm_apply (continuous_const (y:=(1:ℝ)))
  obtain ⟨d,_,hd⟩ := isCompact_Icc.exists_isMaxOn ⟨l,h₀⟩ hDg.nnnorm.continuousOn
  let a₀ : NNReal := ⟨a,ha.le⟩
  let K : NNReal := 2*‖r‖₊^2*a₀*‖deriv G d‖₊
  have hLK (u:ℝ) (hu:u∈Icc l b) : LipschitzWith K (v u) :=
    (v13_gainField_space_uniform hk ha hr hr1 hU hsc hLip x₀ hmode x (hg u hu)
      (deriv G u)).weaken (mul_le_mul_of_nonneg_left (hd hu) zero_le)
  refine ⟨K,hLK l h₀,hLK,L,hL₀,hLD,fun u hu=>?_,fun u hu=>?_⟩
  · let C : NNReal := ⟨Real.exp ((K:ℝ)*(u-l)),(Real.exp_pos _).le⟩
    apply (LipschitzWith.of_dist_le_mul (K:=C) (fun z w => ?_)).continuous
    have h := ColdStartV13.GainGlobal.trajectories_gronwall hLK (hLD z) (hLD w) u hu
    change dist (L z u) (L w u) ≤ Real.exp ((K:ℝ)*(u-l))*dist z w
    simpa only [hL₀,mul_comm] using h
  · exact hm l (hsub l h₀) u (hsub u hu)

end Leg

section Actual

variable {ι : Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 700000 in
/-- The literal ordered implicit rows define a pair of observations
with the exact tilted law at the signed endpoint, transported from
the two original Gaussian rows. -/
theorem ordered_endpoint_law {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1) (x:E)
    (Y Q:E×E→Path)
    (hY:∀p,Y p=affine r t θ (packed x p.1 p.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) :
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    Measure.map (fun p:E×E=>obs r t θ p.1 p.2 (Q p) ⟨1,by norm_num⟩) Γ =
      (pairObservationJoint (gibbs (scaledPotential U a)) (r • x) r t θ).fst := by
  intro Γ
  let F:=scaledPotential U a
  let μ:=gibbs F
  have hInt := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hInt
  let a₀ : NNReal := ⟨a,ha.le⟩
  have hF : ContDiff ℝ 1 F := by
    have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.contDiff _
    exact hU.comp hh
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hQ' (p:E×E) (u:UnitInterval) :
      Q p u=meanForce μ F (width r t θ u) (Y p u) := by
    have hpos := (width_bounds hr hr1 hd u).1.trans_le (width_bounds hr hr1 hd u).2.1
    rw [hQ p u,posteriorForce,meanForce_eq_gradient_smoothed hF hFL hInt hpos]
  obtain ⟨KV,_,hKV,V,hV₀,hVD,hVC,hVlaw⟩ := leg_law hk ha hr hr1 hU hsc hLip x₀ hmode
    (r • x) (gainV θ) (gainV_smooth θ) (show (0:ℝ)<1/2 by norm_num)
    (fun _ hu => gainV_disk (t:=t) hd hu)
  obtain ⟨KH,_,hKH,H,hH₀,hHD,hHC,hHlaw⟩ := leg_law hk ha hr hr1 hU hsc hLip x₀ hmode
    (r • x) (gainH t θ) (gainH_smooth t θ) (show (1/2:ℝ)<1 by norm_num)
    (fun _ hu => gainH_disk hd hu)
  let O:=fun (p:E×E) (u:ℝ)=>obs r t θ p.1 p.2 (Q p) (projIcc (0:ℝ) 1 zero_le_one u)
  have hO₀ (p:E×E) : O p 0=p := by
    have h0 : projIcc (0:ℝ) 1 zero_le_one 0=⟨0,by norm_num⟩ :=
      projIcc_of_mem zero_le_one (by norm_num)
    dsimp only [O]
    rw [h0,obs_vertical _ _ _ _ _ _ _ (by norm_num)]
    simp
  have hmV : (1/2:ℝ)∈Icc 0 (1/2) := by norm_num
  have hmH : (1/2:ℝ)∈Icc (1/2) 1 := by norm_num
  have heH : (1:ℝ)∈Icc (1/2) 1 := by norm_num
  have hVm (p:E×E) : V p (1/2)=O p (1/2) :=
    forward_paths_agree _ hKV V O (fun q=>⟨hV₀ q,hO₀ q⟩) hVD
      (fun q u hu=>obs_vertical_ode r t θ x q.1 q.2 F (Y q) (Q q) (hY q) (hQ' q) u hu) p hmV
  have hH₁ (p:E×E) : H (V p (1/2)) 1=O p 1 := by
    have hh := ColdStartV13.GainGlobal.trajectories_gronwall hKH (hHD (V p (1/2)))
      (fun u hu=>obs_horizontal_ode r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hQ' p) u hu) 1 heH
    rw [hH₀,hVm,dist_self,zero_mul,dist_le_zero] at hh
    rw [hVm]
    exact hh
  have hP : IsProbabilityMeasure (posterior μ r (r • x)) :=
    (ColdStartV13.PosteriorMoments.position_memLp μ hr (r • x)).1
  have hlaw₀ : (pairObservationJoint μ (r • x) r (gainV θ 0).1 (gainV θ 0).2).fst=Γ := by
    have hh : gainV θ 0=(0,0) := by simp [gainV]
    rw [hh,pairObservationJoint_zero_gain μ _ hr,Measure.fst_prod]
  have hJoin : gainH t θ (1/2)=gainV θ (1/2) := by
    simp only [gainH,gainV,Prod.mk.injEq]; constructor <;> ring
  have hEnd : gainH t θ 1=(t,θ)  := by simp [gainH]; ring
  have h1 : projIcc (0:ℝ) 1 zero_le_one 1=⟨1,by norm_num⟩ :=
    projIcc_of_mem zero_le_one (by norm_num)
  change Measure.map (fun p=>obs r t θ p.1 p.2 (Q p) ⟨1,by norm_num⟩) Γ=_
  calc
    _ = Measure.map ((fun p=>H p 1) ∘ (fun p=>V p (1/2))) Γ := by
      congr 1
      funext p
      simpa only [Function.comp_def,O,h1] using (hH₁ p).symm
    _ = Measure.map (fun p=>H p 1) (Measure.map (fun p=>V p (1/2)) Γ) :=
      (Measure.map_map (hHC 1 heH).measurable (hVC (1/2) hmV).measurable).symm
    _ = _ := by
      rw [← hlaw₀,hVlaw (1/2) hmV]
      change Measure.map (fun p=>H p 1)
        (pairObservationJoint μ (r • x) r (gainV θ (1/2)).1 (gainV θ (1/2)).2).fst = _
      rw [← hJoin,hHlaw 1 heH]
      change (pairObservationJoint μ (r • x) r (gainH t θ 1).1 (gainH t θ 1).2).fst = _
      rw [hEnd]

end Actual
end
end ColdStartV13.SignedAngularOrderedLaw
#print axioms ColdStartV13.SignedAngularOrderedLaw.leg_law
#print axioms ColdStartV13.SignedAngularOrderedLaw.ordered_endpoint_law
