import ColdStartV13.ClockActualAxisMeanPrice
import ColdStartV13.VisitZeroGainFreshness

/-! Direct integrated curvature price for the literal raw W coordinate in
the actual randomized momentum observation. The center, z, and Q columns
may depend jointly on momentum and all preceding non-W information. -/
namespace ColdStartV13.ClockActualHistoryMeanPrice
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitExactAxisCurvatureMixing ColdStartV13.PosteriorHessianContinuity
open ColdStartV13.GainAngleFlow ColdStartV13.GainAngleRead ColdStartV13.GainForwardClock
open ColdStartV13.GainActualForwardClock ColdStartV13.ClockActualAxisWeightedWitness
open ColdStartV13.ImplicitRowKernelExact ColdStartV13.GainAxisSharpGeometry
open ColdStartV13.V13PosteriorForce ColdStartV13.ClockActualAxisMeanPrice
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitSpareAttenuation ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitZeroGainFreshness
open scoped ContDiff NNReal ENNReal
noncomputable section
variable {ι : Type} [Fintype ι]
local notation "E" => V ι

set_option maxHeartbeats 1800000 in
theorem actual_axis_quadratic_measurable {U : E→ℝ} {κ a r s : ℝ}
    (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (E×E)→ℝ→E) (hS : ∀ p, S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    : Measurable (fun q : (E×E)×E =>
      actualAxisQuadratic (U:=U) a r s S q.1.1 q.1.2 (WithLp.ofLp q.2)) := by
  let μ := gibbs (scaledPotential U a)
  let F := scaledPotential U a
  let f := meanForce μ F
  let K : ℝ≥0 := ⟨a,ha.le⟩
  have hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ioi (0:ℝ) ×ˢ (univ : Set E)) :=
    actual_meanForce_joint_smooth hk ha hU hsc hLip x₀ hmode 1
  have hK (q : ℝ) (hq : 0<q) (hqR : q≤r) : LipschitzWith K (f q) :=
    actual_meanForce_lipschitz hk ha hU hsc hLip x₀ hmode q hq (hqR.trans hr1)
  obtain ⟨e,b,he,hb,A,hAC,hA₀,_,hPos,hDt⟩ := smooth_even_angle_flow hr hs hs1 f hf K hK
  let B := fun (p : E×E) (t : ℝ) => A t 0 p.1 p.2
  have hB (p : E×E) : B p 0=p.2 ∧ ∀ t ∈ Icc 0 s, HasDerivWithinAt (B p)
      (-r • f (r*Real.sqrt (1-t^2)) (p.1+(r*t) • B p t)) (Icc 0 s) t := by
    refine ⟨hA₀ 0 p.1 p.2, fun t ht => ?_⟩
    have hh := hDt t ⟨by linarith [ht.1],ht.2.trans_lt hb⟩ 0
      (show |(0:ℝ)| ≤ e by simpa using he.le) p.1 p.2
    simpa [B] using hh.hasDerivWithinAt (s:=Icc 0 s)
  let u := projIcc (0:ℝ) 1 zero_le_one
  let τ := fun t : ℝ => s*(u t:ℝ)
  have hτ (t : ℝ) : τ t ∈ Icc 0 s :=
    ⟨mul_nonneg hs.le (u t).2.1,mul_le_of_le_one_right hs.le (u t).2.2⟩
  have hcτ : Continuous τ :=
    continuous_const.mul (continuous_subtype_val.comp continuous_projIcc)
  have hτI (t : ℝ) : τ t ∈ Ioo (-b) b :=
    ⟨by linarith [(hτ t).1],(hτ t).2.trans_lt hb⟩
  let P := (E×E)×E
  let _ : IsProbabilityMeasure pathMeasure := ⟨by simp [pathMeasure,Real.volume_Icc]⟩
  let _ : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode))
  let arg : P×ℝ→AngleState E := fun q => (τ q.2,(0:ℝ),q.1.1.1,q.1.1.2)
  have harg : Continuous arg := (hcτ.comp continuous_snd).prodMk
    (continuous_const.prodMk ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
      (continuous_snd.comp (continuous_fst.comp continuous_fst))))
  have hmap : MapsTo arg univ (Ioo (-b) b ×ˢ (univ : Set (ℝ×(E×E)))) :=
    fun q _ => ⟨hτI q.2,mem_univ _⟩
  have hA : Continuous (fun q : P×ℝ => A (τ q.2) 0 q.1.1.1 q.1.1.2) :=
    continuousOn_univ.mp (hAC.continuousOn.comp harg.continuousOn hmap)
  let Z : P×ℝ→E := fun q => q.1.1.1+(r*τ q.2) • A (τ q.2) 0 q.1.1.1 q.1.1.2
  have hZ : Continuous Z := (continuous_fst.comp (continuous_fst.comp continuous_fst)).add
    ((continuous_const.mul (hcτ.comp continuous_snd)).smul hA)
  let R : P×ℝ→ℝ := fun q => r*Real.sqrt (1-(τ q.2)^2)
  have hR : Continuous R := continuous_const.mul
    (Real.continuous_sqrt.comp (continuous_const.sub ((hcτ.comp continuous_snd).pow 2)))
  let datum : P×ℝ→ℝ×E := fun q => (R q,Z q)
  have hdata : Continuous datum := hR.prodMk hZ
  let k : P×ℝ→ℝ := fun q => smoothHessian μ (R q) (Z q) q.1.2 q.1.2/a
  have hkcont : Continuous k := by
    apply continuous_iff_continuousAt.mpr
    intro q
    have hR' := radius_bounds hr hr1 hs hs1 (u q.2)
    have hc := smoothed_hessian_continuousAt μ (datum q) (hR'.1.trans_le hR'.2.1)
    have hh := hc.comp (f:=datum) (x:=q) hdata.continuousAt
    have hv : Continuous (fun q : P×ℝ => q.1.2) := continuous_snd.comp continuous_fst
    exact ((hh.clm_apply hv.continuousAt).clm_apply hv.continuousAt).div_const a
  have hEq (q : P) : actualAxisQuadratic (U:=U) a r s S q.1.1 q.1.2 (WithLp.ofLp q.2)
      = ∫ t, k (q,t) ∂pathMeasure := by
    unfold actualAxisQuadratic
    apply integral_congr_ae
    apply ae_of_all
    intro t
    have hs' : S q.1 (τ t) = A (τ t) 0 q.1.1 q.1.2 :=
      axis_paths_agree S B f hr hs hs1 K hK hS hB q.1 (τ t) (hτ t)
    change observationHessian F (R (q,t))
      (q.1.1+(r*s*(u t:ℝ)) • S q.1 (τ t)) q.2/a=_
    rw [hs', show r*s*(u t:ℝ)=r*τ t by unfold τ; ring]
    rfl
  exact (funext hEq) ▸ hkcont.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1900000 in
theorem chronologically_fresh_axis_bank {d m : ℕ} {Ω Y J : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Y] [Fintype J]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (e : Fin m → ℝ) {i j : Fin m} (he : e i=0) (hij : i≠j) (β r₀ s₀ : ℝ)
    {P G : Ω→Space d} (hP : Measurable P) (hG : Measurable G)
    {sideInfo : ArraySpace m d × Ω → Y} (hSide : Measurable sideInfo)
    {U : Space d→ℝ} {κ a r s : ℝ} (hk : 1≤κ) (ha : 0<a) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x,U x₀≤U x) (hs : 0<s) (hs1 : s<1)
    (S : (Space d×Space d)→ℝ→Space d) (hS : ∀ p,S p 0=p.2 ∧ ∀ t∈Icc 0 s, HasDerivWithinAt (S p)
      (-r • meanForce (gibbs (scaledPotential U a)) (scaledPotential U a)
        (r*Real.sqrt (1-t^2)) (p.1+(r*t) • S p t)) (Icc 0 s) t)
    (X : Space d×Y→Space d) (hX : Measurable X)
    (Vb : Space d×Y→J→Space d) (hV : ∀ k, Measurable (fun h => Vb h k)) :
    let μ := gibbs (scaledPotential U a)
    let γ := stdGaussian (ArraySpace m d)
    let K := lift (d:=d) (basis i)
    let obs := fun z : ArraySpace m d × Ω => (lift (observedColumn e j β)).adjoint
      (attenuateSample (lift e) (lift (basis j)) r₀ s₀ (P z.2) (z.1,G z.2))
    let data := fun z : ArraySpace m d × Ω => (obs z,sideInfo (remainder K z.1,z.2))
    (∫⁻ z, ∑ k, ENNReal.ofReal (actualAxisQuadratic (U:=U) a r s S (X (data z)) (K.adjoint z.1)
      (WithLp.ofLp (Vb (data z) k))) ∂γ.prod ρ) ≤
    ∫⁻ h, ∑ k, ENNReal.ofReal ((1+a*r^2)*smoothHessian μ r (X h) (Vb h k) (Vb h k)/a)
      ∂(γ.prod ρ).map data := by
  classical
  intro μ γ K obs data
  let F := fun y : Space d×(Space d×Y) => ∑ k, ENNReal.ofReal (actualAxisQuadratic (U:=U) a r s S
    (X y.2) y.1 (WithLp.ofLp (Vb y.2 k)))
  have hF : Measurable F := by
    apply Finset.measurable_sum
    intro k _
    have harg : Measurable (fun y : Space d×(Space d×Y) => ((X y.2,y.1),Vb y.2 k)) :=
      ((hX.comp measurable_snd).prodMk measurable_fst).prodMk ((hV k).comp measurable_snd)
    exact ENNReal.measurable_ofReal.comp
      ((actual_axis_quadratic_measurable hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S hS).comp harg)
  have ho : Measurable obs := by unfold obs attenuateSample replaceProjection; fun_prop
  have hd : Measurable data := ho.prodMk (hSide.comp ((remainder K).continuous.measurable.prodMap measurable_id))
  let π := fun z : ArraySpace m d×Ω => (K.adjoint z.1,data z)
  have hπ : Measurable π := (K.adjoint.continuous.measurable.comp measurable_fst).prodMk hd
  have hprod : (γ.prod ρ).map π=(stdGaussian (Space d)).prod ((γ.prod ρ).map data) :=
    fresh_W_with_actual_momentum ρ e he hij β r₀ s₀ hP hG hSide
  change (∫⁻ z, F (π z) ∂γ.prod ρ) ≤ _
  rw [←lintegral_map hF hπ,hprod,lintegral_prod_symm' F hF]
  exact actual_axis_history_bank ((γ.prod ρ).map data) hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1
    S hS X (fun y k => WithLp.ofLp (Vb y k))

end
end ColdStartV13.ClockActualHistoryMeanPrice
