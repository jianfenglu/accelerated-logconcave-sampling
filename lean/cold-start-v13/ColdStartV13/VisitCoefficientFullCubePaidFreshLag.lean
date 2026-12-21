import ColdStartV13.VisitCoefficientFullCubeFreshLag
import ColdStartV13.VisitCoefficientPackedCovector

namespace ColdStartV13.VisitCoefficientFullCubePaidFreshLag
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledTableAddresses (Root Prefix)
open ColdStartV13.ComparisonTableTree (radius radius_bounds)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitGrid (time tilt)
open ColdStartV13.VisitCoefficientPhysicalDyadic (base list_budget)
open ColdStartV13.VisitCoefficientLocalPiolaLift (direction)
open ColdStartV13.VisitCoefficientFullCubeFeedback (fitted)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_diff norm_liftMap)
open ColdStartV13.VisitFreshPiola (jac jac_eq_fibre)
open ColdStartV13.VisitFreshPullback (gaussianPairPDF pairForceWeight chartLog)
open ColdStartV13.GibbsCurvature (scaledPotential gibbs)
open ColdStartV13.GaussianObservationTwo (pairObservationJoint)
open scoped ContDiff NNReal ENNReal
noncomputable section
set_option maxHeartbeats 1000000
section FixedDimension
variable {d : ℕ}
local notation "X" => V (Fin d)
local notation "Z" => X×X
local notation "Y" => X×Z

def logDefect (C : Data d) (r g h : ℝ) (θ : X→Z≃ᵐZ) (y : Y) :=
  chartLog gaussianPairPDF
    (fun z=>gaussianPairPDF z*pairForceWeight (gibbs (scaledPotential C.U C.a)) y.1 r g h z)
    (θ y.1) (fderiv ℝ (θ y.1)) y.2

def covector (C : Data d) (r g h : ℝ) (θ : X→Z≃ᵐZ) (x : X) (z : Z) :=
  (fderiv ℝ (logDefect C r g h θ) (x,z)).comp (liftMap (fun y : Y=>θ y.1 y.2) (x,z))

/-- Integrability of the literal same Green/Piola covector, for any
actual signed grid observation, before converting the Bochner price. -/
theorem integrable (C : Data d) {r g h : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g^2+h^2<1)
    (u : Times) (θ : X→Z≃ᵐZ) (hθ : ∀ x z,θ x z=fitted C hr hr1 u x z) (x : X) :
    Integrable (fun z=>‖covector C r g h θ x z‖^2) ((stdGaussian X).prod (stdGaussian X)) := by
  let ψ := fun y : Y=>θ y.1 y.2
  let μ := gibbs (scaledPotential C.U C.a)
  have h90 : 90≤C.A := by have h:=C.hA;omega
  obtain ⟨θ',ht,_,hj',hjet⟩:=VisitFreshActualPairChart.actual_pair_chart h90 C.k16 rfl C.cut
    C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode u
  have he : θ'=θ := by funext x;apply MeasurableEquiv.ext;funext z;exact (ht x z).trans (hθ x z).symm
  subst θ'
  obtain ⟨θ',ht,_,_,hj,hbound⟩:=VisitFreshLocalLogPrices.actual_local_prices h90 C.k16 rfl C.cut
    C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode u hg
  have he : θ'=θ := by funext x;apply MeasurableEquiv.ext;funext z;exact (ht x z).trans (hθ x z).symm
  subst θ'
  change ContDiff ℝ 2 (logDefect C r g h θ) at hj
  have hψ : ContDiff ℝ 2 ψ := hj'.of_le (by simp)
  have hJ (y : Y) : jac ψ y=fderiv ℝ (θ y.1) y.2 := jac_eq_fibre ψ (hψ.differentiable (by decide)) y
  have hh (y : Y) : (jac ψ y).det≠0 := by rw [hJ];exact (hjet y).2.1.ne'
  let σ := ((pairObservationJoint μ x r g h).fst).map (θ x).symm
  let m := ∫ z,‖z‖ ∂σ
  let k := (Module.finrank ℝ X:ℝ)
  let C₂ := 18*(14680064*C.q⁻¹^9*C.a)*r⁻¹
  let B := 38*(1+m)+4*k*C₂
  have hm : 0≤m := integral_nonneg fun _=>norm_nonneg _
  have hC₂ : 0≤C₂ := by dsimp [C₂];positivity [C.frame.q_pos,C.pars.1]
  have hk : 0≤k := Nat.cast_nonneg _
  have hgrad (z : Z) : ‖fderiv ℝ (logDefect C r g h θ) (x,z)‖≤B*(1+‖z‖) := by
    have hl : ‖fderiv ℝ (logDefect C r g h θ) (x,z)‖≤38*(‖z‖+m)+4*k*C₂ := (hbound (x,z)).1
    apply hl.trans
    dsimp only [B]
    nlinarith [norm_nonneg z,mul_nonneg hm (norm_nonneg z),mul_nonneg (mul_nonneg hk hC₂) (norm_nonneg z)]
  let P := fun z : Z=>(x,z)
  have hP : Continuous P:=continuous_const.prodMk continuous_id
  have hcont : Continuous (covector C r g h θ x) := ((hj.continuous_fderiv (by norm_num)).comp hP).clm_comp
    ((liftMap_diff ψ hψ hh).continuous.comp hP)
  have hdom := (VisitFreshAnchoredInterpolation.gaussian_radial_pow ((stdGaussian X).prod (stdGaussian X)) 2).const_mul ((8*B)^2)
  apply hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable
  filter_upwards with z
  change ‖‖covector C r g h θ x z‖^2‖≤(8*B)^2*(1+‖z‖)^2
  rw [Real.norm_of_nonneg (sq_nonneg _),←mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have hD : ‖fderiv ℝ ψ (x,z)‖≤3 := ((hjet (x,z)).1).trans (by norm_num)
  have hI : ‖Ring.inverse (jac ψ (x,z))‖≤2 := by rw [hJ];exact (hjet (x,z)).2.2.1
  exact ((fderiv ℝ (logDefect C r g h θ) (x,z)).opNorm_comp_le _).trans
    ((mul_le_mul (hgrad z) (norm_liftMap ψ (x,z) hD hI) (norm_nonneg _)
      ((norm_nonneg _).trans (hgrad z))).trans_eq (by ring))

end FixedDimension

/-- Fresh squared mark with the manuscript's array radius inversion,
in the original fixed-center two-independent-Gaussian disintegration. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ,∀ {d : ℕ} (C : Data d), Amin≤C.A →
      ∀ (i : Root C.p) (b : Prefix C.p C.H) (u : Times),
      let X:=V (Fin d)
      let r:=radius C.q i.val (List.ofFn b.2)
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
      let g:=time C.p (C.q^2) u.2.1
      let h:=tilt (C.q^2) C.L u.2.2
      ∃ θ : X→(X×X)≃ᵐ(X×X),(∀x z,θ x z=fitted C hr.1 hr.2 u x z) ∧
      ∀ x : X,(∫⁻ w,∫⁻ z,ENNReal.ofReal
        (∑ k : Option Bool×Fin d,(covector C r g h θ x (w,z) (direction r (basisDir k)))^2)
        ∂stdGaussian X ∂stdGaussian X)≤ENNReal.ofReal ((base C)⁻¹^target) := by
  obtain ⟨Amin,hFresh⟩:=VisitCoefficientFullCubeFreshLag.actual (target+8)
  refine ⟨Amin,?_⟩
  intro d C hA i b u X r hr g h
  obtain ⟨θ,hθ,hF⟩:=hFresh C hA i b u
  refine ⟨θ,hθ,?_⟩
  intro x
  have hg : g^2+h^2<1 := by
    obtain ⟨A,φ,Ψ,HG⟩:=VisitCoefficientActualEightPortWiring.physical C hr.1 hr.2
    exact (VisitCoefficientFullCubeLaw.actual C hr.1 hr.2 A φ Ψ HG u x).1
  let Γ := (stdGaussian X).prod (stdGaussian X)
  let J := covector C r g h θ x
  let H := fun z : X×X=>(r⁻¹)^2*‖J z‖^2
  have hi : Integrable H Γ := (integrable C hr.1 hr.2 hg u θ hθ x).const_mul _
  have hconv := ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z=>mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  rw [show (∫ z,H z ∂Γ)=(r⁻¹)^2*∫ z,‖J z‖^2 ∂Γ from integral_const_mul _ _] at hconv
  rw [lintegral_prod _ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal] at hconv
  have hpoint (w z : X) :
      (∑ k : Option Bool×Fin d,(J (w,z) (direction r (basisDir k)))^2)≤H (w,z) :=
    (VisitCoefficientPackedCovector.triple hr.1 hr.2 (J (w,z))).trans_eq (by
      change (‖J (w,z)‖*r⁻¹)^2=r⁻¹^2*‖J (w,z)‖^2
      ring)
  calc
    _≤∫⁻ w,∫⁻ z,ENNReal.ofReal (H (w,z)) ∂stdGaussian X ∂stdGaussian X :=
      lintegral_mono (fun w=>lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (hpoint w z)))
    _=ENNReal.ofReal ((r⁻¹)^2*∫ z,‖J z‖^2 ∂Γ) := hconv.symm
    _≤_ := ENNReal.ofReal_le_ofReal ?_
  let D := base C
  have hR : r⁻¹≤D^4 := (list_budget C i b).2.2.2.2.1
  calc
    _≤(D^4)^2*D⁻¹^(target+8) :=
      mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hr.1.le) hR 2) (hF x)
        (integral_nonneg fun _=>sq_nonneg _) (sq_nonneg _)
    _=D⁻¹^target := by
      have hD : D≠0 := by have h:2≤D:=(list_budget C i b).1;linarith
      rw [←pow_mul,pow_add,inv_pow D 8]
      change D^8*(D⁻¹^target*(D^8)⁻¹)=D⁻¹^target
      rw [mul_left_comm,mul_inv_cancel₀ (pow_ne_zero _ hD),mul_one]

end
end ColdStartV13.VisitCoefficientFullCubePaidFreshLag
#print axioms ColdStartV13.VisitCoefficientFullCubePaidFreshLag.integrable
#print axioms ColdStartV13.VisitCoefficientFullCubePaidFreshLag.actual
