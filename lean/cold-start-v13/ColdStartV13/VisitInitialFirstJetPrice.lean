import ColdStartV13.VisitInitialStaticFirstJet
import ColdStartV13.VisitInitialGainScore
import ColdStartV13.V13SignedAngularWickPullback

/-! Dimension-sharp Gaussian price of the true normalized first force jet
uniformly on the full initial interval and in the frozen external center. -/
namespace ColdStartV13.VisitInitialFirstJetPrice
open MeasureTheory ProbabilityTheory InnerProductSpace Set Finset Filter
open ColdStartV13.VisitInitialStaticFirstJet ColdStartV13.VisitInitialGainScore
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.CurvatureBridge
open ColdStartV13.GaussianObservation ColdStartV13.ObservationVelocity
open ColdStartV13.ForceMixing ColdStartV13.GainActualForwardClock ColdStartV13.GainFieldLipschitz
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularWickPullback
open ColdStartV13.QuadratureTensor
open private ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz from ColdStartV13.ForceTestedFrechet
open private ColdStartV13.V13PosteriorForce.scaled_strongConvexOn from ColdStartV13.V13PosteriorForce
open scoped ContDiff Laplacian NNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

private theorem physical_trace_sq (F : E→ℝ) {a : ℝ≥0} (ha : 0<a)
    (hF : ContDiff ℝ 1 F) (hcv : ConvexOn ℝ univ F)
    (hL : LipschitzWith a (fderiv ℝ F)) (hZ : Integrable (fun z=>Real.exp (-F z)) volume)
    {s : ℝ} (hs : 0<s) (y : E) :
    ‖Δ (posteriorForce F s) y‖^2 ≤ (Fintype.card ι : ℝ)*(8*(a:ℝ)/s)^2 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Fin.isValue,Matrix.cons_val_one,
    EuclideanSpace.basisFun_apply]
  exact vector_trace_bound _ (tested_hessian_frob F ha hF hcv hL hZ hs y)

set_option maxHeartbeats 1800000 in
theorem actual_static_first_jet_price {U : E→ℝ} {κ : ℝ} {a : ℝ≥0}
    (hk : 1 ≤ κ) (ha : 0<a)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x - fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (X : E) {v : ℝ} (hv : v∈unit) :
    let F := scaledPotential U a
    let f := meanForce (gibbs F) F
    let g := v/2
    let s := Real.sqrt (1-g^2)
    let ν := (linearObservationJoint (gibbs F) X 1 g s).fst
    let P := fun w => VisitInitialLieForce.jet f X 1 (v,w)
    MemLp P 2 ν ∧ (∫ w, ‖P w‖^2 ∂ν) ≤ 12*(a:ℝ)^2*(Fintype.card ι:ℝ) := by
  intro F f g s ν P
  have hg : g^2 ≤ 1/4 := by
    have h := mul_nonneg (show 0≤v from hv.1) (sub_nonneg.mpr (show v≤1 from hv.2))
    dsimp [g]; nlinarith [hv.1,hv.2]
  have hlt : g^2<1 := by linarith
  have hs : 0<s := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
  have hs2 : s^2 = 1-g^2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
  have hs1 : s≤1 := Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have hd := hU.differentiable one_ne_zero
  have hF : ContDiff ℝ 1 F := hU.comp (show ContDiff ℝ 1 (fun z : E => Real.sqrt (a:ℝ) • z) by fun_prop)
  have hZ := scaled_integrable (show 0<(a:ℝ) from ha)
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hsc hU.continuous x₀ hmode)
  have hcv : ConvexOn ℝ univ F := strongConvexOn_zero.mp
    ((ColdStartV13.V13PosteriorForce.scaled_strongConvexOn (show (0:ℝ)≤a from a.coe_nonneg) hsc).mono (by positivity))
  have hL := ColdStartV13.ForceTestedFrechet.prior_scaled_lipschitz hd a hLip
  have hG := lipschitz_scaled_gradient hd hLip a
  let : IsProbabilityMeasure (gibbs F) := gibbs_probability hZ
  let : IsProbabilityMeasure (linearObservationJoint (gibbs F) X 1 g s) := scalarObservation_probability _ X zero_lt_one g s
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let Y := fun w : E => X+g • w
  let S := fun w : E => w+g • f s (Y w)
  have hf : f s = posteriorForce F s := funext fun y => meanForce_eq_gradient_smoothed hF hG hZ hs y
  have hfs : ContDiff ℝ 3 (f s) := by
    rw [hf]
    exact (posteriorForce_contDiff F ha hF hL hZ hs).of_le (by simp)
  have htrace (y : E) : ‖Δ (f s) y‖^2 ≤ (Fintype.card ι:ℝ)*(8*(a:ℝ)/s)^2 := by
    rw [hf]; exact physical_trace_sq F ha hF hcv hL hZ hs y
  have hD (y : E) : ‖fderiv ℝ (f s) y‖ ≤ a :=
    norm_fderiv_le_of_lipschitz ℝ (actual_meanForce_lipschitz hk (show 0 < (a:ℝ) from ha) hU hsc hLip x₀ hmode s hs hs1)
  have hSC := actual_gain_score_energy hF hG hZ X (r:=1) zero_lt_one hlt (ContinuousLinearMap.id ℝ E)
  have hSid : GaussianHilbertSchmidt.hsSq (ContinuousLinearMap.id ℝ E) = (Fintype.card ι:ℝ) := by
    rw [← GaussianHilbertSchmidt.gaussian_hsSq]
    simpa using (ApproxLMCTransfer.stdGaussian_squared_norm («E» := E)).2
  have hS : MemLp S 2 ν ∧ (∫ w, ‖S w‖^2 ∂ν) ≤ s⁻¹^2*(Fintype.card ι:ℝ) := by
    simpa [S,ν,Y,s,gainScale,shiftedCenter,hSid] using hSC
  have hP (w : E) : P w = (1/2:ℝ) • (fderiv ℝ (f s) (Y w) (S w) - g • Δ (f s) (Y w)) :=
    actual_first_lie_field hk (show 0 < (a:ℝ) from ha) hU hsc hLip x₀ hmode X w hlt
  have htC : Continuous (Δ (f s)) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun ι ℝ)]
    apply continuous_finsetSum
    intro i _
    exact (continuous_eval_const _).comp (hfs.continuous_iteratedFDeriv (m:=2) (by norm_num))
  let C := fun w : E => (1/2:ℝ)*((a:ℝ)^2*‖S w‖^2 + g^2*((Fintype.card ι:ℝ)*(8*(a:ℝ)/s)^2))
  have hcI : Integrable C ν :=
    (((memLp_two_iff_integrable_sq_norm hS.1.aestronglyMeasurable).1 hS.1 |>.const_mul ((a:ℝ)^2)).add (integrable_const _)).const_mul (1/2:ℝ)
  have hcB (w : E) : ‖P w‖^2 ≤ C w := by
    have hdw := (((fderiv ℝ (f s) (Y w)).le_opNorm (S w)).trans (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)))
    have hdw2 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hdw
    have htr := htrace (Y w)
    rw [hP,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2),mul_pow]
    have hsub := norm_sub_le (fderiv ℝ (f s) (Y w) (S w)) (g • Δ (f s) (Y w))
    have hsum := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 hsub
    have hDis := sq_nonneg (‖fderiv ℝ (f s) (Y w) (S w)‖-‖g • Δ (f s) (Y w)‖)
    have hsc : ‖g • Δ (f s) (Y w)‖^2 ≤ g^2*((Fintype.card ι:ℝ)*(8*(a:ℝ)/s)^2) := by
      rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
      exact mul_le_mul_of_nonneg_left htr (sq_nonneg _)
    dsimp only [C]
    rw [mul_pow] at hdw2
    nlinarith only [hdw2,hsc,hsum,hDis]
  have hCP : Continuous P := by
    have Yc : Continuous Y := by unfold Y; fun_prop
    have Sc : Continuous S := by unfold S; fun_prop (disch := assumption)
    rw [show P = _ from funext hP]
    have Dcont : Continuous (fun w => fderiv ℝ (f s) (Y w) (S w)) := ((hfs.continuous_fderiv (by norm_num)).comp Yc).clm_apply Sc
    have Tcont : Continuous (fun w => g • Δ (f s) (Y w)) := (continuous_const (y:=g)).smul (htC.comp Yc)
    exact (continuous_const (y:=(1/2:ℝ))).smul (Dcont.sub Tcont)
  have hpI : Integrable (fun w=>‖P w‖^2) ν := hcI.mono' (hCP.norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun w => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcB w)
  refine ⟨(memLp_two_iff_integrable_sq_norm hCP.aestronglyMeasurable).2 hpI, (integral_mono hpI hcI hcB).trans ?_⟩
  dsimp only [C]
  rw [integral_const_mul,integral_add (((memLp_two_iff_integrable_sq_norm hS.1.aestronglyMeasurable).1 hS.1).const_mul _) (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  have ha0 : 0≤(a:ℝ) := a.coe_nonneg
  have hd0 : (0:ℝ)≤Fintype.card ι := by positivity
  have hmax : (1/2:ℝ)*(s⁻¹^2+g^2*(8/s)^2) ≤ 12 := by
    field_simp [hs.ne']
    nlinarith [hg,hs2]
  have hh := mul_le_mul_of_nonneg_left hS.2 (sq_nonneg (a:ℝ))
  have hprice := mul_le_mul_of_nonneg_right hmax (mul_nonneg (sq_nonneg (a:ℝ)) hd0)
  calc
    _ ≤ (1/2:ℝ)*((a:ℝ)^2*(s⁻¹^2*(Fintype.card ι:ℝ))+g^2*((Fintype.card ι:ℝ)*(8*(a:ℝ)/s)^2)) := by linarith only [hh]
    _ = (1/2:ℝ)*(s⁻¹^2+g^2*(8/s)^2)*((a:ℝ)^2*(Fintype.card ι:ℝ)) := by ring
    _ ≤ _ := hprice.trans_eq (by ring)
end
end ColdStartV13.VisitInitialFirstJetPrice
