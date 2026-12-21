import ColdStartV13.VisitFreshChartControls
import ColdStartV13.VisitFreshOutputEnergy
namespace ColdStartV13.VisitFreshInitialScore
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

private theorem affine_bound {u m M z v : ℝ} (hu : 0≤u) (hM : 0≤M)
    (hm : m≤M) (hz : 0≤z) (hv : 0≤v) :
    u*(z+m)+v ≤ (u*(1+M)+v)*(1+z) := by
  nlinarith only [mul_le_mul_of_nonneg_left hm hu,hu,mul_nonneg (mul_nonneg hu hM) hz,mul_nonneg hv hz]

/-- Entire scheduled initial-chart score Taylor estimate. The only comparator
data used are its genuine reference law and physical same-tape fit cost. No
analytic regularity, moment price, derivative bound, or translated error is
postulated for the scheduled chart or the target density. -/
theorem actual_initial_score {d A K s : ℕ} {κ : ℝ}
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
         ∀ x : Space d,
         let m := (∫ z : Space d, ‖z‖ ∂γ)+2*(1+D)
         let k := (Module.finrank ℝ (Space d):ℝ)
         let G := 17*(1+m)+k*512*a A K
         let H := 1280*a A K*(1+m) + (25+k*(1409286144*(q A K)⁻¹^5*a A K+4*(256*a A K)^2))
         let B := fourthBudget γ G (logBudget γ G (4*D) η)
         (∫ z, ‖(fderiv ℝ j (x,z)).comp (liftMap (fun y : (Space d×Space d)=>θ y.1 y.2) (x,z))‖^2 ∂γ) ≤ 64*(2*k)^2*(3*(sqrt B + sqrt B*sqrt (exp (1:ℝ)) + h^4*∫ z : Space d, (H*(2+‖z‖))^2 ∂γ)/h^2) := by
  intro p F hp μ t b γ
  obtain ⟨θ,he,hp'⟩ := actual_initial_prices hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  refine ⟨θ,he,?_⟩
  intro J j T D η h hTm hLaw hfit hD hη hh hh1 x m k G H B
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
  obtain ⟨θ',he',hh'⟩ := actual_initial_taylor hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have heθ : θ'=θ := by funext y;apply MeasurableEquiv.ext;funext z;exact (he' y z).trans (he y z).symm
  subst θ'
  let ψ := fun y : (Space d×Space d)=>θ y.1 y.2
  let R := (3*(sqrt B + sqrt B*sqrt (exp (1:ℝ)) + h^4*∫ z : Space d, (H*(2+‖z‖))^2 ∂γ)/h^2)
  have hDir (w : (Space d×Space d)) (hw : ‖w‖≤1) : (∫ z, (fderiv ℝ j (x,z) w)^2 ∂γ) ≤ R := by
    have ht := hh' T D η h hTm hLaw hfit hD hη hh hh1 x w hw
    have hw' : ‖h • w.2‖ ≤ 1 := by
      rw [norm_smul,Real.norm_of_nonneg hh.le];exact (mul_le_mul hh1 ((norm_snd_le w).trans hw) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hwz : ‖h • w.2‖^2 ≤ 1 := (pow_le_pow_left₀ (norm_nonneg _) hw' 2).trans_eq (one_pow 2)
    apply (le_div_iff₀ (sq_pos_of_pos hh)).2
    rw [mul_comm]
    exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (exp_le_exp.mpr hwz)) (sqrt_nonneg _))) le_rfl) (by norm_num))
  obtain ⟨hψ,hctrl⟩ := initial_control hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv θ he
  have hc (z : (Space d×Space d)) := hctrl z
  let b := (stdOrthonormalBasis ℝ (Space d)).toBasis
  have h := score_energy (b.prod b) (scalar_size (E:=Space d)) γ ψ (hψ.of_le (by norm_num))
    (fun y=>(hc y).1.ne') j hCtwo x (hg x) (fun z=>(hc (x,z)).2.2) (fun z=>(hc (x,z)).2.1) hDir
  have hcard : (Fintype.card (Fin (Module.finrank ℝ (Space d)) ⊕ Fin (Module.finrank ℝ (Space d))):ℝ)=2*k := by simp [k];ring
  rw [hcard] at h
  exact h
#print axioms actual_initial_score
end
end ColdStartV13.VisitFreshInitialScore

