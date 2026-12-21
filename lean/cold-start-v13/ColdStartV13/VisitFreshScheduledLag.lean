import ColdStartV13.VisitFreshNativeLag
import ColdStartV13.VisitFreshInitialScore
import ColdStartV13.VisitFreshLocalScore
namespace ColdStartV13.VisitFreshScheduledLag
open Set Real MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshPullback ColdStartV13.VisitFreshJointScore ColdStartV13.VisitFreshPairScore
open ColdStartV13.GaussianObservation ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianPosterior
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshNativeLag ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.VisitGrid ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair ColdStartV13.VisitFreshPairForce
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.VisitArrayConditioning
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitFreshChartControls ColdStartV13.VisitFreshActualPairChart
open scoped ContDiff NNReal
noncomputable section

theorem initial {d A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hsc : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀ x,U x₀≤U x)
    (v : ℝ) (hv : v∈Icc (0:ℝ) 1) (θ : Space d→Space d≃ᵐSpace d) :
    let F := posteriorFrame hA hK hdy hCut hk hsc hU hLip x₀ hmode
    let p := s*A
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let W := scaledPotential U (Precision.a A K)
    let μ := gibbs W
    let g := v/2
    let b := sqrt (1-g^2)
    let ψ := fun y : Space d×Space d=>θ y.1 y.2
    let j := fun y : Space d×Space d=>chartLog gaussianPDF' (fun u=>gaussianPDF' u*forceWeight μ y.1 1 g b u)
      (θ y.1) (fun u=>fderiv ℝ (θ y.1) u) y.2
    (∀ x z, θ x z=z-∑ i,primitiveWeight p hp v i • F.force (rootRadius p i) (F.rootSolve x z i)) →
    ∀ y h : Space d×Space d,
      let Q := meanForce μ W b (y.1+g • ψ y)
      let Q₀ := meanForce μ W 1 y.1
      let w := lift ψ y h
      ((fderiv ℝ j y).comp (liftMap ψ y)) h=inner ℝ (Q-Q₀) h.1+inner ℝ (ψ y-y.2+g • Q) h.2-
        (inner ℝ y.2 (w.2-h.2)-divCorrection ψ y h) := by
  intro F p hp W μ g b ψ j hθ
  have ha := Precision.a_pos (A:=A) (by omega : 1≤K)
  let S := sqrt (Precision.a A K) • ContinuousLinearMap.id ℝ (Space d)
  have hW : ContDiff ℝ 1 W := hU.comp S.contDiff
  have hWL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (NNReal.mk _ ha.le)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hb : 0<b := sqrt_pos.mpr (by dsimp [g]; nlinarith [mul_nonneg hv.1 (sub_nonneg.mpr hv.2)])
  obtain ⟨hψ,hpos⟩ := initial_control hA hK hdy hCut hk hsc hU hLip x₀ hmode v hv θ hθ
  have hj (z : Space d×Space d) : jac ψ z=fderiv ℝ (θ z.1) z.2 :=
    jac_eq_fibre ψ (hψ.differentiable (by norm_num)) z
  intro y h
  have H := scalar_lag hW hWL hZ g zero_lt_one hb θ (hψ.of_le (by norm_num)) (fun z=>(hpos z).1) y h
  dsimp only at H
  rw [ContinuousLinearMap.comp_apply,liftMap_apply]
  have he : (fun y : Space d×Space d=>chartLog gaussianPDF' (fun a=>gaussianPDF' a*forceWeight (gibbs W) y.1 1 g b a)
    (θ y.1) (fun a=>jac (fun p : Space d×Space d=>θ p.1 p.2) (y.1,a)) y.2)=j := by
    funext z
    change chartLog _ _ _ (fun a=>jac ψ (z.1,a)) _=_
    simp only [hj,j,μ]
  rw [he] at H
  simpa only [one_mul,GaussianObservation.shiftedCenter] using H

theorem local_row {d B K s : ℕ} {κ r g₁ g₂ : ℝ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : V (Fin d)→ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1) (hsc : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : V (Fin d)) (hmode : ∀ x,U x₀≤U x)
    (u : Times) (hg : g₁^2+g₂^2<1) (θ : V (Fin d)→(V (Fin d)×V (Fin d))≃ᵐ(V (Fin d)×V (Fin d))) :
    let E := V (Fin d)
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let W := scaledPotential U (Precision.a B K)
    let μ := gibbs W
    let ψ := fun z : E×(E×E)=>θ z.1 z.2
    let j := fun z : E×(E×E)=>chartLog gaussianPairPDF (fun x=>gaussianPairPDF x*pairForceWeight μ z.1 r g₁ g₂ x)
      (θ z.1) (fun a=>fderiv ℝ (θ z.1) a) z.2
    (∀ x z,θ x z=z+correction F hr hr1 u x z) →
    ∀ y h : E×(E×E),
      let Y := ψ y
      let Q := meanForce μ W (r*noiseScale g₁ g₂) (y.1+r • (g₁ • Y.1+g₂ • Y.2))
      let Q₀ := meanForce μ W r y.1
      let w := lift ψ y h
      ((fderiv ℝ j y).comp (liftMap ψ y)) h=
        inner ℝ (Q-Q₀) h.1+inner ℝ (Y.1-y.2.1+(r*g₁) • Q) h.2.1+inner ℝ (Y.2-y.2.2+(r*g₂) • Q) h.2.2-
        (inner ℝ y.2.1 (w.2.1-h.2.1)+inner ℝ y.2.2 (w.2.2-h.2.2)-divCorrection ψ y h) := by
  intro E F W μ ψ j hθ
  have ha := Precision.a_pos (A:=B) (by omega : 1≤K)
  let S := sqrt (Precision.a B K) • ContinuousLinearMap.id ℝ E
  have hW : ContDiff ℝ 1 W := hU.comp S.contDiff
  have hWL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (NNReal.mk _ ha.le)
  have hZ := scaled_integrable ha (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  obtain ⟨θ',h',_,hψ',hjet⟩ := actual_pair_chart hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u
  have eq' : θ'=θ := by funext x;apply MeasurableEquiv.ext;funext z;exact (h' x z).trans (hθ x z).symm
  subst θ'
  have hψ : ContDiff ℝ 2 ψ := hψ'.of_le (by simp)
  have hj (z : E×(E×E)) : jac ψ z=fderiv ℝ (θ z.1) z.2 := jac_eq_fibre ψ (hψ.differentiable (by norm_num)) z
  have hpos (z : E×(E×E)) : 0<(jac ψ z).det := by rw [hj];exact (hjet z).2.1
  intro y h
  have H := pair_lag hW hWL hZ g₁ g₂ hr (pair_gain_bounds (E:=E) hr hr1 hg).1 θ hψ hpos y h
  dsimp only at H
  rw [ContinuousLinearMap.comp_apply,liftMap_apply]
  have he : (fun z : E×(E×E)=>chartLog gaussianPairPDF (fun a=>gaussianPairPDF a*pairForceWeight (gibbs W) z.1 r g₁ g₂ a)
    (θ z.1) (fun a=>jac (fun p : E×(E×E)=>θ p.1 p.2) (z.1,a)) z.2)=j := by
    funext z
    change chartLog _ _ _ (fun a=>jac ψ (z.1,a)) _=_
    simp only [hj,j,μ]
    rfl
  rw [he] at H
  exact H
#print axioms initial
#print axioms local_row
end
end ColdStartV13.VisitFreshScheduledLag
