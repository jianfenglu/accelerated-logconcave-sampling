import ColdStartV13.V13SignedAngularOrderedLaw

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

namespace ColdStartV13.SignedAngularPrefixLaw

noncomputable section

open ColdStartV13.SignedAngularOrderedLaw

section Actual

variable {ι : Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

set_option maxHeartbeats 700000 in
theorem actual_prefix_law {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1) (x:E)
    (Y Q:E×E→Path)
    (hY:∀p,Y p=affine r t θ (packed x p.1 p.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u)) (v:UnitInterval) :
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    Measure.map (fun p:E×E=>obs r t θ p.1 p.2 (Q p) v) Γ =
      (pairObservationJoint (gibbs (scaledPotential U a)) (r • x) r (orderedGain t θ false v) (orderedGain t θ true v)).fst := by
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
  have hmV : (1/2:ℝ)∈Set.Icc 0 (1/2) := by norm_num
  have hmH : (1/2:ℝ)∈Set.Icc (1/2) 1 := by norm_num
  let u:ℝ:=v
  have hu : u ∈ Set.Icc (0:ℝ) 1 := v.property
  have hRead : projIcc (0:ℝ) 1 zero_le_one u=v := projIcc_of_mem zero_le_one hu
  have hVm (p:E×E) (s:ℝ) (hs:s∈Set.Icc 0 (1/2)) : V p s=O p s :=
    forward_paths_agree _ hKV V O (fun q=>⟨hV₀ q,hO₀ q⟩) hVD
      (fun q u hu=>obs_vertical_ode r t θ x q.1 q.2 F (Y q) (Q q) (hY q) (hQ' q) u hu) p hs
  have hH (p:E×E) (s:ℝ) (hs:s∈Set.Icc (1/2) 1) : H (V p (1/2)) s=O p s := by
    have hh := ColdStartV13.GainGlobal.trajectories_gronwall hKH (hHD (V p (1/2)))
      (fun u hu=>obs_horizontal_ode r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hQ' p) u hu) s hs
    rw [hH₀,hVm p _ hmV,dist_self,zero_mul,dist_le_zero] at hh
    rw [hVm p _ hmV]
    exact hh
  have hP : IsProbabilityMeasure (posterior μ r (r • x)) :=
    (ColdStartV13.PosteriorMoments.position_memLp μ hr (r • x)).1
  have hlaw₀ : (pairObservationJoint μ (r • x) r (gainV θ 0).1 (gainV θ 0).2).fst=Γ := by
    have hh : gainV θ 0=(0,0) := by simp [gainV]
    rw [hh,pairObservationJoint_zero_gain μ _ hr,Measure.fst_prod]
  have hJoin : gainH t θ (1/2)=gainV θ (1/2) := by
    simp only [gainH,gainV,Prod.mk.injEq]; constructor <;> ring
  change Measure.map (fun p=>obs r t θ p.1 p.2 (Q p) v) Γ=_
  rw [show (fun p:E×E=>obs r t θ p.1 p.2 (Q p) v)=(fun p=>O p u) from
    funext fun p=>by dsimp only [O];rw [hRead]]
  by_cases hs:u≤1/2
  · have hmem:u∈Set.Icc 0 (1/2):=⟨hu.1,hs⟩
    rw [show (fun p=>O p u)=(fun p=>V p u) from funext fun p=>(hVm p u hmem).symm,
      ←hlaw₀,hVlaw u hmem]
    have hgv:(orderedGain t θ false v,orderedGain t θ true v)=gainV θ u:=(gainV_eq v hs).symm
    rw [show orderedGain t θ false v=(gainV θ u).1 from congrArg Prod.fst hgv,
      show orderedGain t θ true v=(gainV θ u).2 from congrArg Prod.snd hgv]
  · have hmem:u∈Set.Icc (1/2) 1:=⟨le_of_not_ge hs,hu.2⟩
    rw [show (fun p=>O p u)=((fun p=>H p u) ∘ (fun p=>V p (1/2))) from
      funext fun p=>(hH p u hmem).symm]
    rw [←Measure.map_map (hHC u hmem).measurable (hVC (1/2) hmV).measurable,←hlaw₀,hVlaw (1/2) hmV]
    change Measure.map (fun p=>H p u)
      (pairObservationJoint μ (r • x) r (gainV θ (1/2)).1 (gainV θ (1/2)).2).fst = _
    rw [←hJoin,hHlaw u hmem]
    have hgh:(orderedGain t θ false v,orderedGain t θ true v)=gainH t θ u:=(gainH_eq v hmem.1).symm
    rw [show orderedGain t θ false v=(gainH t θ u).1 from congrArg Prod.fst hgh,
      show orderedGain t θ true v=(gainH t θ u).2 from congrArg Prod.snd hgh]
end Actual
end
end ColdStartV13.SignedAngularPrefixLaw
#print axioms ColdStartV13.SignedAngularPrefixLaw.actual_prefix_law

