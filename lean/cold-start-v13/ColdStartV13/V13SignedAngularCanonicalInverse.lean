import ColdStartV13.V13SignedAngularOrderedLaw
import ColdStartV13.GainFlowInverseDerivative

/-! Canonical inverse of the two original Gaussian noise blocks at every
prefix of the signed vertical-horizontal flow, not an auxiliary flow. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.GainPath ColdStartV13.GainFlow
open ColdStartV13.GainFlowInverseDerivative ColdStartV13.GainFieldLipschitz
open ColdStartV13.GainWeakTime ColdStartV13.SignedAngularOrderedLaw
open ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge ColdStartV13.ForceMixing
open ColdStartV13.GaussianConvolution ColdStartV13.ImplicitRowVolterra
open ColdStartV13.SignedAngularOrderedLift ColdStartV13.SignedAngularChart
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.SignedAngularSource
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.V13OrderedGainGeometry
open private ColdStartV13.GainGlobal.trajectories_gronwall from ColdStartV13.GainGlobal

namespace ColdStartV13.SignedAngularCanonicalInverse
noncomputable section

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Use uniqueness along an actual ODE leg to identify the endpoint
diffeomorphism, even when its input is itself a previous endpoint. -/
theorem leg_factor {U:E→ℝ} {κ a r : ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (x:E)
    (G:ℝ→Gain) (hG:ContDiff ℝ 1 G) {l b:ℝ} (hlt:l<b)
    (hg:∀u∈Icc l b,G u∈disk)
    (O:(E×E)→ℝ→E×E)
    (hO:∀p u,u∈Icc l b→HasDerivWithinAt (O p)
      (actualVelocity (gibbs (scaledPotential U a)) (scaledPotential U a) r x G u (O p u))
      (Icc l b) u) :
    ∃ Φ:(E×E)≃(E×E), (∀p,O p b=Φ (O p l)) ∧
      ∀z,DifferentiableAt ℝ Φ z ∧ Function.Bijective (fderiv ℝ Φ z) := by
  obtain ⟨_,Φ,A,_,_,hA,hD⟩:=v13_gain_flow_invertible_derivative hk ha hr hr1 hU hsc hLip
    x₀ hmode x G hG hlt hg
  obtain ⟨K,_,hK,_⟩:=leg_law hk ha hr hr1 hU hsc hLip x₀ hmode x G hG hlt hg
  refine ⟨Φ,fun p=>?_,fun z=>?_⟩
  · have hh:=ColdStartV13.GainGlobal.trajectories_gronwall hK ((hA (O p l)).2.2)
        (hO p) b (right_mem_Icc.mpr hlt.le)
    rw [(hA (O p l)).1,dist_self,zero_mul,dist_le_zero] at hh
    exact hh.symm.trans (hA (O p l)).2.1
  · obtain ⟨_,_,_,hJ,hbij⟩:=hD z
    exact ⟨hJ.differentiableAt,hJ.fderiv.symm ▸ hbij⟩
end General

section Actual
variable {ι:Type} [Fintype ι]
local notation "E" => V ι
local notation "Path" => C(UnitInterval,E)

/-- Both true signed Gaussian rows retained as one map: every prefix
is bijective with invertible actual derivative at every original seed. -/
theorem ordered_noise_inverse {U:E→ℝ} {κ a r t θ:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1)
    (hU:ContDiff ℝ 1 U) (hsc:StrongConvexOn univ κ⁻¹ U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀x,U x₀≤U x) (hd:t^2+θ^2<1) (x:E)
    (Y Q:E×E→Path)
    (hY:∀p,Y p=affine r t θ (packed x p.1 p.2)+orderedOp r t θ (Q p))
    (hQ:∀p u,Q p u=posteriorForce (scaledPotential U a) (width r t θ u) (Y p u))
    (u:UnitInterval) :
    let O:=fun p:E×E=>obs r t θ p.1 p.2 (Q p) u
    Function.Bijective O ∧ ∀p,DifferentiableAt ℝ O p ∧ Function.Bijective (fderiv ℝ O p) := by
  let F:=scaledPotential U a
  let μ:=gibbs F
  have hInt := scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  let a₀ : NNReal := ⟨a,ha.le⟩
  have hF : ContDiff ℝ 1 F := by
    have hh : ContDiff ℝ 1 (Real.sqrt a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) :=
      ContinuousLinearMap.contDiff _
    exact hU.comp hh
  have hFL : LipschitzWith a₀ (gradient F) :=
    lipschitz_scaled_gradient (hU.differentiable (by norm_num)) hLip a₀
  have hQ' (p:E×E) (s:UnitInterval) :
      Q p s=meanForce μ F (width r t θ s) (Y p s) := by
    have hpos := (width_bounds hr hr1 hd s).1.trans_le (width_bounds hr hr1 hd s).2.1
    rw [hQ p s,posteriorForce,meanForce_eq_gradient_smoothed hF hFL hInt hpos]
  let O:=fun (p:E×E) (u:ℝ)=>obs r t θ p.1 p.2 (Q p) (projIcc (0:ℝ) 1 zero_le_one u)
  have hO₀ (p:E×E) : O p 0=p := by
    have h0 : projIcc (0:ℝ) 1 zero_le_one 0=⟨0,by norm_num⟩ :=
      projIcc_of_mem zero_le_one (by norm_num)
    dsimp only [O]
    rw [h0,obs_vertical _ _ _ _ _ _ _ (by norm_num)]
    simp
  have hvert {b:ℝ} (hb:0<b) (hb':b≤1/2) :
      ∃ Φ:(E×E)≃(E×E), (∀p,O p b=Φ p) ∧
        ∀p,DifferentiableAt ℝ Φ p ∧ Function.Bijective (fderiv ℝ Φ p) := by
    have hsub : Icc (0:ℝ) b ⊆ Icc 0 (1/2) := Icc_subset_Icc_right hb'
    obtain ⟨Φ,he,hder⟩:=leg_factor hk ha hr hr1 hU hsc hLip x₀ hmode (r • x)
      (gainV θ) (gainV_smooth θ) hb (fun s hs=>gainV_disk (t:=t) hd (hsub hs)) O
      (fun p s hs=>(obs_vertical_ode r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hQ' p)
        s (hsub hs)).mono hsub)
    exact ⟨Φ,fun p=>by rw [he,hO₀],hder⟩
  have hres : ∃ Φ:(E×E)≃(E×E), (∀ p,O p (u:ℝ)=Φ p) ∧
        ∀p,DifferentiableAt ℝ Φ p ∧ Function.Bijective (fderiv ℝ Φ p) := by
    rcases eq_or_lt_of_le u.2.1 with hu|hu
    · refine ⟨Equiv.refl _,fun p=>by rw [← hu,hO₀]; rfl,fun p=>?_⟩
      change DifferentiableAt ℝ id p ∧ Function.Bijective (fderiv ℝ id p)
      rw [fderiv_id]; exact ⟨differentiableAt_id, Function.bijective_id⟩
    by_cases hmid:(u:ℝ)≤1/2
    · exact hvert hu hmid
    have hmid':(1/2:ℝ)<(u:ℝ):=lt_of_not_ge hmid
    have hsub : Icc (1/2:ℝ) (u:ℝ) ⊆ Icc (1/2) 1 := Icc_subset_Icc_right u.2.2
    obtain ⟨Φ,hΦ,hDΦ⟩:=hvert (by norm_num : (0:ℝ)<1/2) le_rfl
    obtain ⟨Ψ,hΨ,hDΨ⟩:=leg_factor hk ha hr hr1 hU hsc hLip x₀ hmode (r • x)
      (gainH t θ) (gainH_smooth t θ) hmid' (fun s hs=>gainH_disk hd (hsub hs)) O
      (fun p s hs=>(obs_horizontal_ode r t θ x p.1 p.2 F (Y p) (Q p) (hY p) (hQ' p)
        s (hsub hs)).mono hsub)
    refine ⟨Φ.trans Ψ,fun p=>by rw [hΨ,hΦ]; rfl,fun p=>?_⟩
    change DifferentiableAt ℝ (Ψ ∘ Φ) p ∧ Function.Bijective (fderiv ℝ (Ψ ∘ Φ) p)
    rw [fderiv_comp _ (hDΨ (Φ p)).1 (hDΦ p).1]
    exact ⟨(hDΨ _).1.comp p (hDΦ _).1,(hDΨ _).2.comp (hDΦ _).2⟩
  obtain ⟨Φ,hΦ,hD⟩:=hres
  have he : (fun p:E×E=>obs r t θ p.1 p.2 (Q p) u)=Φ := by
    funext p; simpa only [O,projIcc_of_mem zero_le_one u.2] using hΦ p
  change Function.Bijective (fun p:E×E=>obs r t θ p.1 p.2 (Q p) u) ∧ _
  rw [he]
  exact ⟨Φ.bijective,hD⟩
end Actual
end
end ColdStartV13.SignedAngularCanonicalInverse
#print axioms ColdStartV13.SignedAngularCanonicalInverse.leg_factor
#print axioms ColdStartV13.SignedAngularCanonicalInverse.ordered_noise_inverse

