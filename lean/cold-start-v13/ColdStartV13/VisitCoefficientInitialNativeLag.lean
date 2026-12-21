import ColdStartV13.VisitCoefficientInitialNativeLagRow
import ColdStartV13.VisitCoefficientPackedCovector
namespace ColdStartV13.VisitCoefficientInitialNativeLag
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitFreshPhysicalSplit
open ColdStartV13.VisitCoefficientInitialPiola ColdStartV13.VisitCoefficientInitialPiolaLift
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitInitialOutputMarkedEnergy
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitController ColdStartV13.Quadrature ColdStartV13.QuadratureError
open ColdStartV13.VisitRootMomentumInverse ColdStartV13.VisitInitialMarkedReadWeights
open ColdStartV13.VisitCoefficientInitialZeroFibre ColdStartV13.VisitCoefficientInitialNativePrice
open ColdStartV13.VisitInitialLagMarkedEnergy ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open ColdStartV13.VisitFreshNativeLag ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.ComparisonTableBounds ColdStartV13.VisitCoefficientBlockExtraction
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Bool×Fin d)
local notation "Y" => X×X

def priceField (C : Data d) (t : ℝ) (θ : X→X≃ᵐX) (x z : X) :=
  (fderiv ℝ (logChart C t θ) (x,z)).comp (liftMap (fun y : Y=>θ y.1 y.2) (x,z))

theorem integrable (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {θ : X→X≃ᵐX}
    (hθ : Matches C t θ) (x : X) : Integrable (fun z=>‖priceField C t θ x z‖^2) (stdGaussian X) := by
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  let ψ := fun y : Y=>θ y.1 y.2
  obtain ⟨hψ,hc⟩ := VisitFreshChartControls.initial_control hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv θ hθ
  obtain ⟨θ',ht',_,_,hj,hbound⟩ := VisitFreshInitialLogPrices.actual_initial_prices hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have he : θ'=θ := by funext a;apply MeasurableEquiv.ext;funext v;exact (ht' a v).trans (hθ a v).symm
  subst θ'
  have hs : 2*t/2=t := by ring
  simp only [hs] at hj hbound
  change ContDiff ℝ 2 (logChart C t θ) at hj
  let μ := gibbs (scaledPotential C.U C.a)
  let σ := ((linearObservationJoint μ x 1 t (sqrt (1-t^2))).fst).map (θ x).symm
  let m := ∫z,‖z‖ ∂σ
  let k := (Module.finrank ℝ X:ℝ)*512*C.a
  let G := 17*(1+m)+k
  have hm : 0≤m := integral_nonneg (fun _=>norm_nonneg _)
  have hk : 0≤k := mul_nonneg (by positivity) C.pars.1.le
  have hbound' (z : X) : ‖fderiv ℝ (logChart C t θ) (x,z)‖≤G*(1+‖z‖) := by
    have hz : ‖fderiv ℝ (logChart C t θ) (x,z)‖≤17*(‖z‖+m)+k := (hbound x z).1
    apply hz.trans
    dsimp only [G]
    nlinarith [norm_nonneg z,mul_nonneg hm (norm_nonneg z),mul_nonneg hk (norm_nonneg z)]
  let ins := fun z : X=>(x,z)
  have hI : Continuous ins := continuous_const.prodMk continuous_id
  have hC : Continuous (priceField C t θ x) :=
    ((hj.continuous_fderiv (by norm_num)).comp hI).clm_comp ((liftMap_diff ψ (hψ.of_le (by norm_num : (2:ℕ∞ω)≤3)) (fun y=>(hc y).1.ne')).continuous.comp hI)
  have hdom := (VisitFreshAnchoredInterpolation.gaussian_radial_pow (stdGaussian X) 2).const_mul ((8*G)^2)
  apply hdom.mono' ((hC.norm.pow 2).aestronglyMeasurable)
  filter_upwards with z
  change ‖‖priceField C t θ x z‖^2‖≤(8*G)^2*(1+‖z‖)^2
  rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hL := norm_liftMap ψ (x,z) (hc (x,z)).2.2 (hc (x,z)).2.1
  apply ((fderiv ℝ (logChart C t θ) (x,z)).opNorm_comp_le _).trans
  exact (mul_le_mul (hbound' z) hL (norm_nonneg _) ((norm_nonneg _).trans (hbound' z))).trans_eq (by ring)

theorem energy_le (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) {θ : X→X≃ᵐX}
    (hθ : Matches C t θ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (x : X) {p : ℝ} (hp : 10≤p) :
    VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ 0 x p≤ENNReal.ofReal (∫ z,‖priceField C t θ x z‖^2 ∂stdGaussian X) := by
  rw [score_eq C ht Λ ζ x hp,ofReal_integral_eq_lintegral_ofReal (integrable C ht hθ x) (ae_of_all _ (fun _=>sq_nonneg _))]
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  simp_rw [row C ht hθ]
  exact VisitCoefficientPackedCovector.binary _

def tolerance (C : Data d) (accuracy : ℝ) :=
  let k := (Module.finrank ℝ X:ℝ)
  VisitFreshScoreTolerance.threshold accuracy (VisitFreshMomentPrices.price d 2)
    (VisitFreshMomentPrices.price d 14) 17 (k*512*C.a) (1280*C.a)
    (25+k*(1409286144*C.q⁻¹^5*C.a+4*(256*C.a)^2)) (2*k) (sqrt (exp 1))

theorem small (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) :
    let μ := gibbs (scaledPotential C.U C.a)
    ∃ S : X×X→ℝ→X, (∀v,S v 0=v.2 ∧ ∀s∈Icc (0:ℝ) (1/2),HasDerivWithinAt (S v)
       (-((1:ℝ)) • GainSkewScalar.axisForce μ (scaledPotential C.U C.a) 1 v.1 s (S v s)) (Icc (0:ℝ) (1/2)) s) ∧
     ∀ accuracy : ℝ, 0≤accuracy →
       (∀x,(∫z,‖S (x,z) t-B C.frame t x z‖^2 ∂stdGaussian X)≤(tolerance C accuracy)⁻¹^322/4) →
       ∀ (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (x : X) {p : ℝ}, 10≤p →
       VisitCoefficientInitialOmega.scoreEnergy C t Λ ζ 0 x p≤ENNReal.ofReal ((tolerance C accuracy)⁻¹) := by
  intro μ
  have hA : 90≤C.A := by have := C.hA;omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨S,hS,θ,hθ,hcost⟩ := VisitFreshInitialEndpoint.actual hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hs : 2*t/2=t := by ring
  simp only [hs] at hcost
  refine ⟨S,hS,?_⟩
  intro acc ha hfit Λ _ ζ x p hp
  have hm : Matches C t θ := hθ
  have hf (x : X) : (∫z,‖S (x,z) t-θ x z‖^2 ∂stdGaussian X)≤(tolerance C acc)⁻¹^322/4 := by
    simpa only [literal C t hm] using hfit x
  have hE := (energy_le C ht hm Λ ζ x hp).trans (ENNReal.ofReal_le_ofReal (hcost acc ha hf x))
  exact hE

end
end ColdStartV13.VisitCoefficientInitialNativeLag
#print axioms ColdStartV13.VisitCoefficientInitialNativeLag.tape_eq
#print axioms ColdStartV13.VisitCoefficientInitialNativeLag.row
#print axioms ColdStartV13.VisitCoefficientInitialNativeLag.small

