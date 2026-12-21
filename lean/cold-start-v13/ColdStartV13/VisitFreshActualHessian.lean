import ColdStartV13.VisitFreshSlopeBudget
import ColdStartV13.VisitFreshTapeJets
import ColdStartV13.VisitFreshRootHigher
import ColdStartV13.VisitRootMomentumThirdJet
import ColdStartV13.VisitFreshCentering
import ColdStartV13.VisitFreshJointScore
namespace ColdStartV13.VisitFreshActualHessian
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw ColdStartV13.VisitArrayConditioning
open ColdStartV13.ComparisonMomentStep ColdStartV13.GainActualForwardClock
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.Precision
open ColdStartV13.VisitFreshInitialPricing ColdStartV13.VisitFreshRootHigher ColdStartV13.VisitRootMomentumInverse
open ColdStartV13.VisitFreshCentering ColdStartV13.VisitFreshJointScore ColdStartV13.VisitFreshPullback
open ColdStartV13.GaussianObservation ColdStartV13.GaussianPosterior
open scoped NNReal ContDiff BigOperators
noncomputable section
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedAddCommGroup (X→L[ℝ]Y) := ContinuousLinearMap.toNormedAddCommGroup
private local instance {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    NormedSpace ℝ (X→L[ℝ]Y) := ContinuousLinearMap.toNormedSpace
private theorem fibre_lip_two {E : Type*} [NormedAddCommGroup E] {e : E→E→E} {c : ℝ} (hc : c≤1)
    (h : ∀ x z x' z', ‖(e x z-z)-(e x' z'-z')‖≤c*(‖x-x'‖+(1/2)*‖z-z'‖)) (x : E) :
    LipschitzWith 2 (e x) := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [dist_eq_norm,dist_eq_norm]
  let G := (e x z-z)-(e x z'-z')
  have he : e x z-e x z'=(z-z')+G := by dsimp [G]; abel
  rw [he]
  have hG := h x z x z'
  simp only [sub_self,norm_zero,zero_add] at hG
  calc _ ≤ ‖z-z'‖+‖G‖ := norm_add_le .. 
       _ ≤ ‖z-z'‖+1*((1/2)*‖z-z'‖) := add_le_add le_rfl (hG.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
       _ ≤ _ := by norm_num; linarith [norm_nonneg (z-z')]

private theorem tapeJacobian_C2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ψ : E×E→E) (h : ContDiff ℝ 3 ψ) :
    ContDiff ℝ 2 (fun q : E×E => fderiv ℝ (fun u => ψ (q.1,u)) q.2) := by
  let I := ContinuousLinearMap.inr ℝ E E
  let J := (ContinuousLinearMap.compL ℝ E (E×E) E).flip I
  have he : (fun q : E×E => fderiv ℝ (fun u => ψ (q.1,u)) q.2) = J ∘ fderiv ℝ ψ := by
    funext z
    have hi : HasFDerivAt (fun u : E => (z.1,u)) I z.2 := (hasFDerivAt_const (x:=z.2) z.1).prodMk (hasFDerivAt_id _)
    exact ((h.differentiable (by norm_num : (3:ℕ∞ω)≠0) z).hasFDerivAt.comp z.2 hi).fderiv
  rw [he]
  exact J.contDiff.comp (h.fderiv_right (m:=2) (by norm_num))

/-- The full scalar Hessian cost at the original scheduled chart with all
input-force and inverse terms eliminated. Its only higher-order term is the
actual forward map's third derivative, not the inverse chart or an assumed
growth/smoothness hypothesis. -/
theorem actual_initial_hessian_growth {d A K s : ℕ} {κ : ℝ}
    (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hU : ContDiff ℝ 1 U) (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : Space d) (hmode : ∀ x, U x₀≤U x) (v : ℝ) (hv : v∈Icc (0:ℝ) 1) :
    let p := s*A
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    let μ := gibbs (scaledPotential U (a A K))
    let t := v/2
    let b := Real.sqrt (1-t^2)
    ∃ θ : Space d → Space d ≃ᵐ Space d,
       (∀ x z, θ x z = z - ∑ j, primitiveWeight p hp v j • F.force (rootRadius p j) (F.rootSolve x z j)) ∧
       let D := fun p : Space d×Space d => fderiv ℝ (θ p.1) p.2
       let j := fun p : Space d×Space d => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 1 t b y)
         (θ p.1) (fun u => D (p.1,u)) p.2
       ContDiff ℝ 2 j ∧ ∀ x z,
         let σ := ((linearObservationJoint μ x 1 t b).fst).map (θ x).symm
         ‖fderiv ℝ (fderiv ℝ j) (x,z)‖ ≤ 25 + 1280*(a A K)*(‖z‖+∫ u, ‖u‖ ∂σ) +
           Module.finrank ℝ (Space d)*(2*‖iteratedFDeriv ℝ 3 (fun q : Space d×Space d => θ q.1 q.2) (x,z)‖ + 4*(256*a A K)^2) := by
  intro p F hp μ t b
  obtain ⟨e,he,hH⟩ := actual_initial_hessian_price hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  obtain ⟨g,hg,hP⟩ := actual_root_price hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have heg : e=g := by funext x; ext z; rw [he,hg]
  subst g
  obtain ⟨g,hg,_,h3,_⟩ := actual_initial_momentum_diffeomorphism_three (depth:=0) hA hK hdy hCut hk hSC hU hLip x₀ hmode v hv
  have heg : e=g := by funext x; ext z; rw [he,hg]
  subst g
  have ha0 := a_pos (A:=A) (K:=K) (by omega : 1≤K)
  have ha1 : a A K ≤ 1 := by
    have h := scheduled_row_inputs hA hK hdy hCut
    exact pow_le_one₀ h.2.1.le (h.2.2.1.trans (by norm_num))
  have hfor := h3.of_le (by norm_num : (2:ℕ∞ω)≤3)
  have hSlope (x z : Space d) := VisitFreshSlopeBudget.actual_slope_budget
    (fun y : Space d×Space d => e y.1 y.2) (h3.differentiable (by norm_num : (3:ℕ∞ω)≠0))
    (fun x z x' z' => ((hP x z x' z').1).trans (mul_le_mul_of_nonneg_right ha1 (by positivity))) x z
  have hLipE (x : Space d) : LipschitzWith 2 (e x) :=
    fibre_lip_two ha1 (fun x z x' z' => (hP x z x' z').1) x
  have hLipI (x : Space d) : LipschitzWith 2 (e x).symm :=
    fibre_lip_two ha1 (fun x z x' z' => (hP x z x' z').2) x
  let θ (x) : Space d ≃ᵐ Space d := ⟨e x,(hLipE x).continuous.measurable,(hLipI x).continuous.measurable⟩
  let V := scaledPotential U (a A K)
  let S : Space d →L[ℝ] Space d := Real.sqrt (a A K) • ContinuousLinearMap.id ℝ (Space d)
  have hV : ContDiff ℝ 1 V := hU.comp S.contDiff
  have hVL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨a A K,ha0.le⟩:NNReal)
  have hZ := scaled_integrable ha0 (gibbs_integrable_of_mode (inv_pos.mpr (zero_lt_one.trans_le hk)) hSC hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have ht0 : 0≤t := by dsimp [t];linarith [hv.1]
  have ht1 : t≤1/2 := by dsimp [t];linarith [hv.2]
  have ht : 0<1-t^2 := by nlinarith only [ht0,ht1,mul_nonneg ht0 (sub_nonneg.mpr ht1)]
  have hb : 0<b := Real.sqrt_pos.mpr ht
  have hvb : b^2+t^2=1 := by dsimp [b];rw [Real.sq_sqrt ht.le];ring
  refine ⟨θ,he,?_⟩
  intro D j
  let ψ := fun p : Space d×Space d => θ p.1 p.2
  have hD₂ : ContDiff ℝ 2 D := tapeJacobian_C2 ψ h3
  have hD (z : Space d×Space d) : 0<(D z).det := (VisitFreshSlopeBudget.det_and_inverse (hSlope z.1 z.2).1).1
  refine ⟨native_joint_log_C2 μ t zero_lt_one hb θ hD hfor hD₂,?_⟩
  intro x z σ
  let : NormedAddCommGroup (Space d→L[ℝ]Space d) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (Space d→L[ℝ]Space d) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup ((Space d×Space d)→L[ℝ](Space d→L[ℝ]Space d)) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ ((Space d×Space d)→L[ℝ](Space d→L[ℝ]Space d)) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup ((Space d×Space d)→L[ℝ]((Space d×Space d)→L[ℝ](Space d→L[ℝ]Space d))) := ContinuousLinearMap.toNormedAddCommGroup
  let T := ψ (x,z)
  let Q := meanForce μ V (1*b) (shiftedCenter x 1 t T)
  let Q₀ := meanForce μ V 1 x
  let m := ‖z‖+∫ u, ‖u‖ ∂σ
  have hrad : 0≤∫ u, ‖u‖ ∂σ := integral_nonneg (fun _ => norm_nonneg _)
  have hm : ‖z‖≤m := le_add_of_nonneg_right hrad
  have hm0 := (norm_nonneg z).trans hm
  have hQ := v13_scalar_preadjoint_growth hk ha0 zero_lt_one (by norm_num : (1:ℝ)≤1) hb hvb hU hSC hLip x₀ hmode x
    (θ x) (hLipE x) (hLipI x) z
  have hG : a A K * ‖1*t‖ * (2:NNReal) ≤ 1 := by
    simp only [one_mul,Real.norm_of_nonneg ht0,NNReal.coe_ofNat]
    nlinarith only [mul_le_mul ha1 ht1 ht0 zero_le_one]
  have hnorm : ‖1*t‖≤1/2 := by simpa only [one_mul,Real.norm_of_nonneg ht0] using ht1
  have hKsum : (2:NNReal) + ‖1*t‖*(a A K*‖1*t‖*(2:NNReal)) ≤ (3:ℝ) := by
    have h := mul_le_mul hnorm hG (by positivity : 0≤a A K*‖1*t‖*(2:NNReal)) (by norm_num : 0≤(1/2:ℝ))
    norm_num only [NNReal.coe_ofNat] at h ⊢; linarith only [h]
  have hR : ‖T+(1*t) • Q‖ ≤ 5*m := by
    rw [show T+(1*t) • Q = (T-z+(1*t) • Q)+z by abel]
    refine (norm_add_le ..).trans ((add_le_add hQ.2 hm).trans ?_)
    have h := mul_le_mul_of_nonneg_right hKsum hm0
    change ‖z‖+_ * m+m ≤ _
    linarith
  let J := Ring.inverse (D (x,z))
  have hi : ‖J‖≤2 := (VisitFreshSlopeBudget.det_and_inverse (hSlope x z).1).2
  have hψ : ‖fderiv ℝ ψ (x,z)‖≤3 := (hSlope x z).2
  have hDcap := (tapeJacobian_bound ψ hfor (x,z)).2.trans (hH (x,z)).1
  let d' := (Module.finrank ℝ (Space d):ℝ)
  let fQ := fun u : Space d×Space d => meanForce μ V (1*b) (shiftedCenter u.1 1 t (ψ u))
  let fQ₀ := fun u : Space d×Space d => meanForce μ V 1 u.1
  have hdfψ := hfor.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  have hdfD := hD₂.differentiable (by norm_num : (2:ℕ∞ω)≠0)
  obtain ⟨hq,hq₀,hqN,hqN₀⟩ := v13_fresh_force_jets (g:=t) hk ha0 zero_lt_one (by norm_num : (1:ℝ)≤1) hb hvb
      hU hSC hLip x₀ hmode ψ (x,z) (hdfψ _)
  have hQN : ‖fderiv ℝ fQ (x,z)‖ ≤ 3 := by
    refine hqN.trans ?_
    calc _ ≤ 1*(1+(1/2:ℝ)*3) := by gcongr
         _ ≤ 3 := by norm_num
  have hQN₀ : ‖fderiv ℝ fQ₀ (x,z)‖ ≤ 1 := hqN₀.trans ha1
  have hdcap := VisitFreshTapeJets.tape_jacobian_hessian ψ h3 (x,z)
  have hcap := native_joint_hessian_cap hV hVL hZ t zero_lt_one hb θ (x,z) hD hdfψ hdfD
    ((hfor.fderiv_right (m:=1) (by norm_num)).differentiable_one _)
    ((hD₂.fderiv_right (m:=1) (by norm_num)).differentiable_one _) hq hq₀
  change ‖fderiv ℝ (fderiv ℝ j) (x,z)‖ ≤ ‖fderiv ℝ fQ (x,z)‖+‖fderiv ℝ fQ₀ (x,z)‖+
    ‖T+(1*t) • Q‖*‖fderiv ℝ (fderiv ℝ ψ) (x,z)‖+
    (‖fderiv ℝ ψ (x,z)‖+‖1*t‖*‖fderiv ℝ fQ (x,z)‖)*‖fderiv ℝ ψ (x,z)‖+1+
    d'*(‖J‖*‖fderiv ℝ (fderiv ℝ D) (x,z)‖+‖J‖^2*‖fderiv ℝ D (x,z)‖^2) at hcap
  have hH₂ : ‖fderiv ℝ (fderiv ℝ ψ) (x,z)‖≤256*a A K := (hH (x,z)).1
  have hdim : 0≤d' := Nat.cast_nonneg _
  change ‖fderiv ℝ (fderiv ℝ D) (x,z)‖ ≤ ‖iteratedFDeriv ℝ 3 ψ (x,z)‖ at hdcap
  calc _ ≤ _ := hcap
       _ ≤ 3+1+(5*m)*(256*a A K)+(3+(1/2:ℝ)*3)*3+1+
           d'*(2*‖iteratedFDeriv ℝ 3 ψ (x,z)‖+2^2*(256*a A K)^2) := by gcongr
       _ ≤ _ := by
         change _ ≤ 25+1280*a A K*m+d'*(2*‖iteratedFDeriv ℝ 3 ψ (x,z)‖+4*(256*a A K)^2)
         linarith only
#print axioms actual_initial_hessian_growth
end
end ColdStartV13.VisitFreshActualHessian