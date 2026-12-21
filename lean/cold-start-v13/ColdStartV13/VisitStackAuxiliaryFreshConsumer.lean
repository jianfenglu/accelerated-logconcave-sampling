import ColdStartV13.VisitCoefficientLocalNativeLagThreshold

namespace ColdStartV13.VisitStackAuxiliaryFreshConsumer
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.GaussianSobolev
open ColdStartV13.VisitGrid ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitFreshLocalScore ColdStartV13.VisitFreshScoreTolerance
open ColdStartV13.VisitFreshLocalLogPrices ColdStartV13.VisitFreshActualPairChart
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshOutputEnergy
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientLocalNativeLagThreshold
open ColdStartV13.VisitFreshPullback ColdStartV13.GaussianObservation
open ColdStartV13.VisitFreshPairInverse
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Z" => X×X

def sourceLog (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→Z≃ᵐZ) (y : X×Z) :=
  chartLog gaussianPairPDF (fun w=>gaussianPairPDF w*pairForceWeight μ y.1 r g₁ g₂ w)
    (θ y.1) (fderiv ℝ (θ y.1)) y.2

def sourceScore (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→Z≃ᵐZ) (y : X×Z) :
    (X×Z)→L[ℝ]ℝ :=
  (fderiv ℝ (sourceLog μ r g₁ g₂ θ) y).comp (liftMap (fun z : X×Z=>θ z.1 z.2) y)

/-- Arbitrary actual cube readout, consuming a genuine same-law
coupling, without reselecting the fit, A or the flow. -/
theorem from_coupling (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (u : Times) (T : X→Z→Z) (θ : X→Z≃ᵐZ) (t : ℝ) (ht : 0≤t) :
    let r := radius C.q i.val (List.ofFn a.2)
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let g₁ := time C.p (C.q^2) u.2.1
    let g₂ := tilt (C.q^2) C.L u.2.2
    let μ := gibbs (scaledPotential C.U C.a)
    let γ := (stdGaussian X).prod (stdGaussian X)
    let τ₀ := τ C r t
    (∀x z,θ x z=z+correction C.frame hr.1 hr.2 u x z) →
    g₁^2+g₂^2<1 →
    (∀x,Measurable (T x)) →
    (∀x,γ.map (T x)=(pairObservationJoint μ x r g₁ g₂).fst) →
    (∀x,MemLp (fun z=>T x z-θ x z) 2 γ) →
    (∀x,(∫ z,‖T x z-θ x z‖^2 ∂γ)≤τ₀⁻¹^322/4) →
    ∀x,Continuous (fun z=>sourceScore μ r g₁ g₂ θ (x,z)) ∧
      Integrable (fun z=>‖sourceScore μ r g₁ g₂ θ (x,z)‖^2) γ ∧
      (∫z,‖sourceScore μ r g₁ g₂ θ (x,z)‖^2 ∂γ)≤τ₀⁻¹ := by
  intro r hr g₁ g₂ μ γ τ₀ hθ hg hTm hLaw hM hR x
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨θ',hθ',hP⟩ := actual_local_score hA C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc C.hlip
    C.x₀ C.hmode u hg
  have hEq : θ'=θ := by
    funext x
    apply MeasurableEquiv.ext
    funext z
    exact (hθ' x z).trans (hθ x z).symm
  subst θ'
  let k := (Module.finrank ℝ X:ℝ)
  let b := 14680064*C.q⁻¹^9*C.a
  let c₂ := 18*b*r⁻¹
  let c₃ := 162*b*(r⁻¹)^2
  let D := τ₀⁻¹^322/4
  have hp₂ := VisitFreshMomentPrices.pair (E:=X) 2
  have hp₁₄ := VisitFreshMomentPrices.pair (E:=X) 14
  rw [show Module.finrank ℝ X=d from finrank_euclideanSpace_fin] at hp₂ hp₁₄
  have hk : 0≤k := Nat.cast_nonneg _
  have hc₂ : 0≤c₂ := by dsimp [c₂,b];positivity [C.frame.q_pos,C.pars.1,hr.1]
  have hc₃ : 0≤c₃ := by dsimp [c₃,b];positivity [C.frame.q_pos,C.pars.1,hr.1]
  let J := fun w : X×Z=>(fderiv ℝ (sourceLog μ r g₁ g₂ θ) w).comp
    (liftMap (fun v : X×Z=>θ v.1 v.2) w)
  have hClear (z : Z) : sourceScore μ r g₁ g₂ θ (x,z)=J (x,z) := rfl
  simp_rw [hClear]
  have hRegular : Continuous (fun z=>J (x,z)) ∧ Integrable (fun z=>‖J (x,z)‖^2) γ := by
    obtain ⟨θ',h',_,hψ,hjet⟩ := actual_pair_chart hA C.k16 rfl C.cut C.hk hr.1 hr.2
      C.hU C.hsc C.hlip C.x₀ C.hmode u
    have he : θ'=θ := by
      funext y
      apply MeasurableEquiv.ext
      funext z
      exact (h' y z).trans (hθ y z).symm
    subst θ'
    obtain ⟨θ',h',_,_,hJ,hbound⟩ := actual_local_prices hA C.k16 rfl C.cut C.hk hr.1 hr.2
      C.hU C.hsc C.hlip C.x₀ C.hmode u hg
    have he : θ'=θ := by
      funext y
      apply MeasurableEquiv.ext
      funext z
      exact (h' y z).trans (hθ y z).symm
    subst θ'
    let ψ := fun y : X×Z=>θ y.1 y.2
    have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
    have hJac (y : X×Z) : jac ψ y=fderiv ℝ (θ y.1) y.2 := jac_eq_fibre ψ (hψ₂.differentiable (by norm_num)) y
    have hDet (y : X×Z) : (jac ψ y).det≠0 := by rw [hJac]; exact (hjet y).2.1.ne'
    let m := ∫w,‖w‖ ∂((pairObservationJoint μ x r g₁ g₂).fst.map (θ x).symm)
    let G := 38*(1+m)+4*k*c₂
    have hm : 0≤m := integral_nonneg fun _=>norm_nonneg _
    have hJ' : ContDiff ℝ 2 (sourceLog μ r g₁ g₂ θ) := hJ
    have hcont : Continuous (fun z : Z=>J (x,z)) :=
      ((hJ'.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_comp
        ((liftMap_diff ψ hψ₂ hDet).continuous.comp (continuous_const.prodMk continuous_id))
    refine ⟨hcont,?_⟩
    have hdom := (VisitFreshAnchoredInterpolation.gaussian_radial_pow γ 2).const_mul ((8*G)^2)
    apply hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable
    filter_upwards with z
    have hRaw : ‖fderiv ℝ (sourceLog μ r g₁ g₂ θ) (x,z)‖≤38*(‖z‖+m)+4*k*c₂ := (hbound (x,z)).1
    have hGrad : ‖fderiv ℝ (sourceLog μ r g₁ g₂ θ) (x,z)‖≤G*(1+‖z‖) := by
      apply hRaw.trans
      dsimp only [G]
      nlinarith [mul_nonneg hm (norm_nonneg z),mul_nonneg (mul_nonneg hk hc₂) (norm_nonneg z)]
    have hDer : ‖fderiv ℝ ψ (x,z)‖≤3 := ((hjet (x,z)).1).trans (by norm_num)
    have hInv : ‖Ring.inverse (jac ψ (x,z))‖≤2 := by rw [hJac]; exact (hjet (x,z)).2.2.1
    change ‖‖J (x,z)‖^2‖≤(8*G)^2*(1+‖z‖)^2
    rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ((fderiv ℝ (sourceLog μ r g₁ g₂ θ) (x,z)).opNorm_comp_le _).trans
      ((mul_le_mul hGrad (norm_liftMap ψ (x,z) hDer hInv) (norm_nonneg _)
        ((norm_nonneg _).trans hGrad)).trans_eq (by ring))
  refine ⟨hRegular.1,hRegular.2,?_⟩
  change (∫ z,‖J (x,z)‖^2 ∂γ)≤(VisitFreshScoreTolerance.threshold t (2*VisitFreshMomentPrices.price d 2)
    (2*VisitFreshMomentPrices.price d 14) 38 (4*k*c₂) (16*c₂)
    (36+2*k*(2*c₃+4*c₂^2)) (3*k) (Real.sqrt (Real.exp 2)))⁻¹
  apply VisitFreshScoreTolerance.reduce γ t _ _ _ _ _ _ _ _ _ ht
    (by norm_num) (by positivity) (by positivity) (by positivity) (Real.sqrt_nonneg _) hp₂ hp₁₄
  intro η h hη hh hh₁
  exact hP T D η h hTm hLaw hM hR hη hh hh₁ x
end
end ColdStartV13.VisitStackAuxiliaryFreshConsumer
#print axioms ColdStartV13.VisitStackAuxiliaryFreshConsumer.from_coupling
