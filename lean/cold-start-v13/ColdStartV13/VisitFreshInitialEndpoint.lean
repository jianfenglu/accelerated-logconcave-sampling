import ColdStartV13.VisitFreshObservationMoments
import ColdStartV13.VisitFreshScoreTolerance
import ColdStartV13.VisitFreshScalarLaw
import ColdStartV13.VisitFreshInitialScore
open private fibre_lip_two from ColdStartV13.VisitFreshActualHessian
namespace ColdStartV13.VisitFreshInitialEndpoint
open ColdStartV13.VisitFreshScheduledTaylor ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitFreshProductBasis ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshChartControls
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshInitialPricing ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitFreshInitialLogPrices ColdStartV13.VisitFreshPullbackRadius ColdStartV13.VisitFreshSameTapeTaylor
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace

theorem actual {d A K s : ℕ} {κ : ℝ}
    (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀≤U x) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let μ := gibbs (scaledPotential U (a A K))
    let t := v/2
    let b := sqrt (1-t^2)
    let γ := stdGaussian (Space d)
    ∃ S : Space d×Space d→ℝ→Space d, (∀ y,S y 0=y.2 ∧ ∀ v'∈Icc (0:ℝ) (1/2),HasDerivWithinAt (S y)
      (-((1:ℝ)) • GainSkewScalar.axisForce μ (scaledPotential U (a A K)) 1 y.1 v' (S y v')) (Icc (0:ℝ) (1/2)) v') ∧
    ∃ θ : Space d → Space d ≃ᵐ Space d,
       (∀ x z, θ x z = z - ∑ i, primitiveWeight p hp v i • F.force (rootRadius p i) (F.rootSolve x z i)) ∧
       let J := fun p : Space d×Space d => fderiv ℝ (θ p.1) p.2
       let j := fun p : Space d×Space d => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 1 t b y)
         (θ p.1) (fun u => J (p.1,u)) p.2
       let T := fun x z=>S (x,z) t
       ∀ accuracy : ℝ,0≤accuracy→
       let k := (Module.finrank ℝ (Space d):ℝ)
       let τ := VisitFreshScoreTolerance.threshold accuracy (VisitFreshMomentPrices.price d 2)
         (VisitFreshMomentPrices.price d 14) 17 (k*512*a A K) (1280*a A K)
         (25+k*(1409286144*(q A K)⁻¹^5*a A K+4*(256*a A K)^2)) (2*k) (sqrt (exp 1))
       (∀ x,(∫ z,‖T x z-θ x z‖^2 ∂γ)≤τ⁻¹^322/4) → ∀ x : Space d,
         (∫ z,‖(fderiv ℝ j (x,z)).comp (liftMap (fun y : Space d×Space d=>θ y.1 y.2) (x,z))‖^2 ∂γ)≤τ⁻¹ := by
  intro p F hp μ t b γ
  have ha : 0<a A K := a_pos (by omega)
  obtain ⟨S,hS,_,_⟩ := GainSkewScalar.v13_scalar_skew_weak_stationary hk ha (r:=1) zero_lt_one le_rfl hU hSC hLip x₀ hmode
    (s:=(1/2:ℝ)) (by norm_num) (by norm_num)
  have ht : t∈Icc (0:ℝ) (1/2) := ⟨by dsimp [t];linarith [hv.1], by dsimp [t];linarith [hv.2]⟩
  have hRef (x : Space d) := VisitFreshScalarLaw.any_axis hk ha (r:=1) zero_lt_one le_rfl hU hSC hLip x₀ hmode
    (s:=(1/2:ℝ)) (by norm_num) (by norm_num) S hS x t ht
  obtain ⟨θ,hθ,hP⟩ := VisitFreshInitialScore.actual_initial_score hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  refine ⟨S,hS,θ,hθ,?_⟩
  intro J j T goal hgoal k τ hD x
  let : IsProbabilityMeasure μ := gibbs_probability (scaled_integrable ha
    (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode))
  have hq := (scheduled_row_inputs hA hK hdy hCut).2.1
  have ha1 : a A K≤1 := pow_le_one₀ hq.le ((scheduled_row_inputs hA hK hdy hCut).2.2.1.trans (by norm_num))
  have hbd : 0<1-t^2 := by nlinarith [sq_nonneg (1/2-t),mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  have hb : 0<b := sqrt_pos.mpr hbd
  have hvar : b^2+t^2=1 := by rw [show b^2=1-t^2 from sq_sqrt hbd.le];ring
  obtain ⟨g,hg,hgP⟩ := actual_root_price hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have hL (y : Space d) : LipschitzWith 2 (θ y) := by
    rw [show (⇑(θ y) : Space d→Space d)=g y from funext (fun z=>(hθ y z).trans (hg y z).symm)]
    exact fibre_lip_two ha1 (fun x z x' z'=>(hgP x z x' z').1) y
  have hmoment (y : Space d) : MemLp (fun z=>T y z-θ y z) 2 γ :=
    (VisitFreshObservationMoments.scalar μ y zero_lt_one hb hvar (T y) (hRef y).1 (hRef y).2).sub
      (VisitFreshAutomaticRMS.of_lip γ (θ y) (hL y))
  have hp2 := VisitFreshMomentPrices.scalar (E:=Space d) 2
  have hp14 := VisitFreshMomentPrices.scalar (E:=Space d) 14
  rw [finrank_euclideanSpace_fin] at hp2 hp14
  let D := τ⁻¹^322/4
  have hk0 : 0≤k := Nat.cast_nonneg _
  apply VisitFreshScoreTolerance.reduce γ goal _ _ 17 (k*512*a A K) (1280*a A K)
    (25+k*(1409286144*(q A K)⁻¹^5*a A K+4*(256*a A K)^2)) (2*k) (sqrt (exp 1)) _ hgoal
    (by norm_num) (by positivity) (by positivity) (by positivity) (sqrt_nonneg _) hp2 hp14
  intro η h hη hh hh1
  exact hP T D η h (fun y=>(hRef y).1) (fun y=>(hRef y).2) hmoment hD hη hh hh1 x
#print axioms actual
end
end ColdStartV13.VisitFreshInitialEndpoint
