import ColdStartV13.VisitFreshInitialLogPrices
import ColdStartV13.VisitFreshPullbackRadius
namespace ColdStartV13.VisitFreshScheduledTaylor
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

private theorem affine_bound {u m M z v : ℝ} (hu : 0≤u) (hM : 0≤M)
    (hm : m≤M) (hz : 0≤z) (hv : 0≤v) :
    u*(z+m)+v ≤ (u*(1+M)+v)*(1+z) := by
  nlinarith only [mul_le_mul_of_nonneg_left hm hu,hu,mul_nonneg (mul_nonneg hu hM) hz,mul_nonneg hv hz]

/-- Entire scheduled initial-chart score Taylor estimate. The only comparator
data used are its genuine reference law and physical same-tape fit cost. No
analytic regularity, moment price, derivative bound, or translated error is
postulated for the scheduled chart or the target density. -/
theorem actual_initial_taylor {d A K s : ℕ} {κ : ℝ}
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
    ∃ θ : Space d → Space d ≃ᵐ Space d,
       (∀ x z, θ x z = z - ∑ i, primitiveWeight p hp v i • F.force (rootRadius p i) (F.rootSolve x z i)) ∧
       let J := fun p : Space d×Space d => fderiv ℝ (θ p.1) p.2
       let j := fun p : Space d×Space d => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 1 t b y)
         (θ p.1) (fun u => J (p.1,u)) p.2
       ∀ (T : Space d→Space d→Space d) (D η h : ℝ), (∀ x, Measurable (T x)) →
         (∀ x,γ.map (T x)=(linearObservationJoint μ x 1 t b).fst) →
         (∀ x,MemLp (fun z=>T x z-θ x z) 2 γ) →
         (∀ x,(∫ z, ‖T x z-θ x z‖^2 ∂γ)≤D) → 0<η → 0<h → h≤1 →
         ∀ (x : Space d) (w : Space d×Space d), ‖w‖≤1 →
         let m := (∫ z : Space d, ‖z‖ ∂γ)+2*(1+D)
         let k := (Module.finrank ℝ (Space d):ℝ)
         let G := 17*(1+m)+k*512*a A K
         let H := 1280*a A K*(1+m) + (25+k*(1409286144*(q A K)⁻¹^5*a A K+4*(256*a A K)^2))
         let B := fourthBudget γ G (logBudget γ G (4*D) η)
         h^2*(∫ z, (fderiv ℝ j (x,z) w)^2 ∂γ) ≤
           3*(sqrt B + sqrt B*sqrt (exp (‖h • w.2‖^2)) + h^4 * ∫ z : Space d, (H*(2+‖z‖))^2 ∂γ) := by
  intro p F hp μ t b γ
  obtain ⟨θ,he,hp'⟩ := actual_initial_prices hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  refine ⟨θ,he,?_⟩
  intro J j T D η h hTm hLaw hfit hD hη hh hh1 x w hw m k G H B
  let ν := fun y=> (linearObservationJoint μ y 1 t b).fst
  let σ := fun y=> (ν y).map (θ y).symm
  obtain ⟨hinv,hdens,hCtwo,hbounds⟩ := hp'
  have ha := a_pos (A:=A) (K:=K) (by omega : 1≤K)
  have hq := (scheduled_row_inputs hA hK hdy hCut).2.1
  have hk0 : 0≤k := Nat.cast_nonneg _
  have hD0 : 0≤D := (integral_nonneg fun z=>sq_nonneg ‖T x z-θ x z‖).trans (hD x)
  have hm0 : 0≤m := by dsimp [m];positivity
  have hm (y : Space d) : (∫ z, ‖z‖ ∂σ y) ≤ m := by
    have e := pullback_radius γ (θ y) (hinv y) (T y) (hTm y) (hfit y) (hD y)
    rw [hLaw y] at e
    exact e
  have hj : Differentiable ℝ j := hCtwo.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hj' : Differentiable ℝ (fderiv ℝ j) := (hCtwo.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hg (y z : Space d) : ‖fderiv ℝ j (y,z)‖≤G*(1+‖z‖) :=
    ((hbounds y z).1).trans (affine_bound (by norm_num : (0:ℝ)≤17) hm0 (hm y) (norm_nonneg z) (by positivity))
  have hhess (p : Space d×Space d) : ‖fderiv ℝ (fderiv ℝ j) p‖≤H*(1+‖p.2‖) := by
    have hc := (hbounds p.1 p.2).2
    have hc' := affine_bound (u:=1280*a A K)
        (v:=25+k*(1409286144*(q A K)⁻¹^5*a A K+4*(256*a A K)^2))
        (by positivity) hm0 (hm p.1) (norm_nonneg p.2) (by positivity)
    linarith only [hc,hc']
  have hg' (y z : Space d) : ‖fderiv ℝ (fun u=>j (y,u)) z‖≤G*(1+‖z‖) := by
    let I := ContinuousLinearMap.inr ℝ (Space d) (Space d)
    have hI : HasFDerivAt (fun u : Space d=>(y,u)) I z := (hasFDerivAt_const (x:=z) y).prodMk (hasFDerivAt_id _)
    have hJ := ((hj (y,z)).hasFDerivAt.comp z hI).fderiv
    change fderiv ℝ (fun u=>j (y,u)) z = _ at hJ
    rw [hJ]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
      (show ‖I‖≤1 from I.opNorm_le_bound zero_le_one (fun u=>by simp [I,Prod.norm_def])) (norm_nonneg _))).trans ((mul_one _).le.trans (hg y z))
  have hcost (y : Space d) : ((2:NNReal):ℝ)^2*(∫ z, ‖T y z-θ y z‖^2 ∂γ)≤4*D := by
    norm_num only [NNReal.coe_ofNat, Nat.reducePow]
    linarith only [hD y]
  apply scalar_same_tape_taylor θ hinv T hTm j hj hj' (by dsimp [G];positivity) (by dsimp [H];positivity)
    hη hh hh1 hg' hhess _ hfit hcost x w hw
  intro y
  rw [hLaw y]
  exact hdens y
#print axioms actual_initial_taylor
end
end ColdStartV13.VisitFreshScheduledTaylor

