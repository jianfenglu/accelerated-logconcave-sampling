import ColdStartV13.VisitCoefficientLocalNativeLag
import ColdStartV13.VisitCoefficientPackedCovector
namespace ColdStartV13.VisitCoefficientLocalLagEnergy
open Set Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableBounds ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitShift
open ColdStartV13.VisitFreshPiola ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitCoefficientPairPiola ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitCoefficientLocalPiolaChart ColdStartV13.VisitCoefficientLocalNativeLag
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitFreshActualPairChart
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.VisitFreshLiteralPair ColdStartV13.GaussianObservationTwo ColdStartV13.GaussianPosterior
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ENNReal ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Y" => X×(X×X)
local notation "Z" => X×X

def G (C : Data d) (r : ℝ) (term : Bool) (θ : X→Z≃ᵐZ) (x : X) (z : Z) :=
  (fderiv ℝ (logChart C r term θ) (x,z)).comp (liftMap (fun y : Y=>θ y.1 y.2) (x,z))

theorem integral (C : Data d) {r : ℝ} (hr : 0<r) (hr1 : r≤1) (term : Bool) (t : Icc (0:ℝ) 1)
    {θ : X→Z≃ᵐZ} (hθ : Matches C hr hr1 term t θ) (x : X) :
    Integrable (fun z=>‖G C r term θ x z‖^2) ((stdGaussian X).prod (stdGaussian X)) := by
  let ψ := fun y : Y=>θ y.1 y.2
  let g := VisitLocalLagTableEnergy.gain term C.q
  have hA : 90≤C.A := by have := C.hA;omega
  have hg : g^2+(0:ℝ)^2<1 := by
    cases term
    · norm_num [g,VisitLocalLagTableEnergy.gain]
    · have hw := VisitCoefficientConcreteMatrices.gain_range C
      simp only [g,VisitLocalLagTableEnergy.gain,ite_true]
      norm_num1
      nlinarith [mul_pos (sub_pos.mpr hw.2) (by linarith [hw.1] : 0<1+endpoint (C.q^2))]
  obtain ⟨θ',ht,_,hj',hjet⟩:=actual_pair_chart hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode (times term t)
  have he : θ'=θ := by funext x;apply MeasurableEquiv.ext;funext z;exact (ht x z).trans (hθ x z).symm
  subst θ'
  obtain ⟨θ',hth,_,_,hj,hbound⟩:=VisitFreshLocalLogPrices.actual_local_prices hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode (times term t) hg
  have he : θ'=θ := by funext x;apply MeasurableEquiv.ext;funext z;exact (hth x z).trans (hθ x z).symm
  subst θ'
  change ContDiff ℝ 2 (logChart C r term θ) at hj
  have hψ : ContDiff ℝ 2 ψ := hj'.of_le (by simp)
  have hJ (y:Y) : jac ψ y=fderiv ℝ (θ y.1) y.2 := jac_eq_fibre ψ (hψ.differentiable (by decide)) y
  have hh (y:Y) : (jac ψ y).det≠0 := by rw [hJ];exact (hjet y).2.1.ne'
  let σ := ((pairObservationJoint (gibbs (scaledPotential C.U C.a)) x r g 0).fst).map (θ x).symm
  let m := ∫ z,‖z‖ ∂σ
  let k := (Module.finrank ℝ X:ℝ)
  let C₂ := 18*(14680064*C.q⁻¹^9*C.a)*r⁻¹
  let B := 38*(1+m)+4*k*C₂
  have hm : 0≤m := integral_nonneg fun _=>norm_nonneg _
  have hC₂ : 0≤C₂ := by dsimp [C₂];positivity [C.frame.q_pos,C.pars.1]
  have hk : 0≤k := Nat.cast_nonneg _
  have hgrad (z:Z) : ‖fderiv ℝ (logChart C r term θ) (x,z)‖≤B*(1+‖z‖) := by
    have h : ‖fderiv ℝ (logChart C r term θ) (x,z)‖≤38*(‖z‖+m)+4*k*C₂ := (hbound (x,z)).1
    apply h.trans
    dsimp only [B]
    nlinarith [norm_nonneg z,mul_nonneg hm (norm_nonneg z),mul_nonneg (mul_nonneg hk hC₂) (norm_nonneg z)]
  let T := fun z:Z=>(x,z)
  have hT : Continuous T:=continuous_const.prodMk continuous_id
  have hcont : Continuous (G C r term θ x) := ((hj.continuous_fderiv (by norm_num)).comp hT).clm_comp
    ((liftMap_diff ψ hψ hh).continuous.comp hT)
  have hdom := (VisitFreshAnchoredInterpolation.gaussian_radial_pow ((stdGaussian X).prod (stdGaussian X)) 2).const_mul ((8*B)^2)
  apply hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable
  filter_upwards with z
  change ‖‖G C r term θ x z‖^2‖≤(8*B)^2*(1+‖z‖)^2
  rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hD : ‖fderiv ℝ ψ (x,z)‖≤3 := ((hjet (x,z)).1).trans (by norm_num)
  have hI : ‖Ring.inverse (jac ψ (x,z))‖≤2 := by rw [hJ];exact (hjet (x,z)).2.2.1
  exact ((fderiv ℝ (logChart C r term θ) (x,z)).opNorm_comp_le _).trans
    ((mul_le_mul (hgrad z) (norm_liftMap ψ (x,z) hD hI) (norm_nonneg _)
      ((norm_nonneg _).trans (hgrad z))).trans_eq (by ring))

theorem fibre (C : Data d) (u : C.ClockChoice) (i : Root C.p) (a : Prefix C.p C.H)
    (term : Bool) (θ : X→Z≃ᵐZ) (x : X) :
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let r := radius C.q i.val (List.ofFn a.2)
    Matches C hr.1 hr.2 term (u i a) θ →
      (∫⁻ w,∫⁻ g,ENNReal.ofReal (∑k,(gaussianE C u i a term .lag x w g k)^2) ∂stdGaussian X ∂stdGaussian X)≤
       ENNReal.ofReal ((r⁻¹)^2*∫ z,‖G C r term θ x z‖^2 ∂(stdGaussian X).prod (stdGaussian X)) := by
  intro hr r hθ
  let Γ := (stdGaussian X).prod (stdGaussian X)
  let H := fun z : Z=>(r⁻¹)^2*‖G C r term θ x z‖^2
  have hi : Integrable H Γ := (integral C hr.1 hr.2 term (u i a) hθ x).const_mul _
  have hconv := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z=>mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [show (∫ z,H z ∂Γ)=(r⁻¹)^2*∫ z,‖G C r term θ x z‖^2 ∂Γ from integral_const_mul _ _] at hconv
  rw [hconv,lintegral_prod _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
  apply lintegral_mono;intro w;apply lintegral_mono;intro g
  apply ENNReal.ofReal_le_ofReal
  simp_rw [row C u i a term θ x (w,g) _ hθ]
  have hh := VisitCoefficientPackedCovector.triple hr.1 hr.2 (G C r term θ x (w,g))
  exact hh.trans_eq (by simp [H,r,mul_pow,mul_comm])
end
end ColdStartV13.VisitCoefficientLocalLagEnergy
#print axioms ColdStartV13.VisitCoefficientLocalLagEnergy.fibre

