import ColdStartV13.VisitParametricGaussianHessian
import ColdStartV13.VisitGaussianHessianL1
import ColdStartV13.VisitClockPayoffFubini

/-! In one Gaussian fibre each genuine matrix coordinate is jointly
Borel and its L¹ norm has an explicit uniform bound.  This is enough
to integrate the observed matrix along any finite physical window. -/
namespace ColdStartV13.VisitGaussianFibreClock

open MeasureTheory ProbabilityTheory Finset Real WithLp InnerProductSpace
open ColdStartV13.VisitParametricGaussianHessian ColdStartV13.VisitGaussianHessianL1
open ColdStartV13.VisitClockPayoffFubini ColdStartV13.GaussianConvolution ColdStartV13.HeatTail
open scoped RealInnerProductSpace
noncomputable section

variable {P I : Type*} [MeasurableSpace P] [Fintype I]
local notation "Vec" I:max => (EuclideanSpace ℝ I)
local notation "Mat" I:max => (EuclideanSpace ℝ (I×I))

def fibreQ (μ : Measure (Vec I)) (a r : P → ℝ) (q : P×Vec I) : Mat I :=
  toLp 2 (fun ij =>
    let e := (EuclideanSpace.basisFun I ℝ) ij.1
    let g := (EuclideanSpace.basisFun I ℝ) ij.2
    ⟪e,g⟫ - parametricHessian μ a r e g q)

theorem fibreQ_measurable (μ : Measure (Vec I)) [IsFiniteMeasure μ]
    {a r : P → ℝ} (ha : Measurable a) (hr : Measurable r) :
    Measurable (fibreQ μ a r) := by
  let b := EuclideanSpace.basisFun I ℝ
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I×I => ℝ)
  have h : Measurable (fun q : P×Vec I => fun ij : I×I =>
      ⟪b ij.1,b ij.2⟫-parametricHessian μ a r (b ij.1) (b ij.2) q) :=
    Measurable.of_eval (fun ij : I×I =>
      measurable_const.sub (parametricHessian_measurable μ ha hr (b ij.1) (b ij.2)))
  exact E.symm.continuous.measurable.comp h

omit [MeasurableSpace P] in
theorem fibreQ_entry_L1 (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    (a r : P → ℝ) (p : P) (hp : 0 < r p) (ij : I×I) :
    let m := heatLaw (gainPrior μ a p) ((r p)^2)
    Integrable (fun y => fibreQ μ a r (p,y) ij) m ∧
      (∫ y, |fibreQ μ a r (p,y) ij| ∂m) ≤ 1+(1+(Fintype.card I:ℝ))/((r p)^2) := by
  dsimp only
  let ν := gainPrior μ a p
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff
    (show AEMeasurable (fun x : Vec I => a p • x) μ from by fun_prop)).mpr inferInstance
  let b := EuclideanSpace.basisFun I ℝ
  have he := b.orthonormal.norm_eq_one ij.1
  have hg := b.orthonormal.norm_eq_one ij.2
  have hL := gaussian_relative_hessian_L1 ν (sq_pos_of_pos hp) (b ij.1) (b ij.2) he hg
  simp only [Real.sqrt_sq hp.le,finrank_euclideanSpace] at hL
  have hEq (x : Vec I) : fibreQ μ a r (p,x) ij =
      ⟪b ij.1,b ij.2⟫-fderiv ℝ (fderiv ℝ (smoothedPotential ν (r p))) x (b ij.1) (b ij.2) := by
    change ⟪b ij.1,b ij.2⟫ - parametricHessian μ a r (b ij.1) (b ij.2) (p,x) = _
    rw [parametricHessian_eq μ a r (b ij.1) (b ij.2) p x hp]
  simp_rw [hEq]
  exact hL

omit [MeasurableSpace P] in
theorem mat_norm_le_abs_sum (A : Mat I) : ‖A‖ ≤ ∑ ij : I×I, |A ij| := by
  let b := EuclideanSpace.basisFun (I×I) ℝ
  have hRep : A = ∑ ij : I×I, A ij • b ij := by
    simpa only [b,EuclideanSpace.basisFun_repr] using (b.sum_repr A).symm
  calc
    _ = ‖∑ ij : I×I, A ij • b ij‖ := congrArg norm hRep
    _ ≤ ∑ ij : I×I, ‖A ij • b ij‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,b.orthonormal.norm_eq_one,mul_one,Real.norm_eq_abs]

theorem fibreQ_L1 (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    {a r : P → ℝ} (ha : Measurable a) (hr : Measurable r) (p : P) (hp : 0 < r p) :
    let m := heatLaw (gainPrior μ a p) ((r p)^2)
    Integrable (fun y => fibreQ μ a r (p,y)) m ∧
      (∫ y, ‖fibreQ μ a r (p,y)‖ ∂m) ≤
        (Fintype.card I:ℝ)^2*(1+(1+(Fintype.card I:ℝ))/((r p)^2)) := by
  dsimp only
  let m := heatLaw (gainPrior μ a p) ((r p)^2)
  have hL (ij : I×I) := fibreQ_entry_L1 μ a r p hp ij
  have hI : Integrable (fun y => ∑ ij : I×I, |fibreQ μ a r (p,y) ij|) m :=
    integrable_finsetSum _ (fun ij _ => (hL ij).1.abs)
  have hQ : Integrable (fun y => fibreQ μ a r (p,y)) m :=
    hI.mono' (((fibreQ_measurable μ ha hr).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun y => mat_norm_le_abs_sum _)
  refine ⟨hQ, (integral_mono hQ.norm hI (fun _ => mat_norm_le_abs_sum _)).trans ?_⟩
  rw [integral_finsetSum _ (fun ij _ => (hL ij).1.abs)]
  calc
    _ ≤ ∑ _ : I×I, (1+(1+(Fintype.card I:ℝ))/((r p)^2)) := sum_le_sum (fun ij _ => (hL ij).2)
    _ = _ := by simp only [sum_const,card_univ,Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul,pow_two]

theorem fibreQ_clock_integrable (μ : Measure (Vec I)) [IsProbabilityMeasure μ]
    (upper : Measure (Vec I)) [IsProbabilityMeasure upper] (ρ : Measure P) [IsFiniteMeasure ρ]
    {a r : P → ℝ} (ha : Measurable a) (hr : Measurable r)
    (Y : P×(Vec I×Vec I) → Vec I) (hY : Measurable Y) {C : ℝ}
    (hL : ∀ᵐ p ∂ρ, 0 < r p ∧ ((r p)^2)⁻¹ ≤ C ∧
      (upper.prod (stdGaussian (Vec I))).map (fun z => Y (p,z)) =
        heatLaw (gainPrior μ a p) ((r p)^2)) (χ : P → ℝ) (hχ : Measurable χ)
    (hB : ∀ p, 0 ≤ χ p ∧ χ p ≤ 1) :
    Integrable (fun q : P×(Vec I×Vec I) => χ q.1 • fibreQ μ a r (q.1,Y q))
      (ρ.prod (upper.prod (stdGaussian (Vec I)))) := by
  let ζ := upper.prod (stdGaussian (Vec I))
  let V := fun q : P×(Vec I×Vec I) => χ q.1 • fibreQ μ a r (q.1,Y q)
  have hmV : Measurable V :=
    (hχ.comp measurable_fst).smul ((fibreQ_measurable μ ha hr).comp (measurable_fst.prodMk hY))
  refine product_integrable_from_uniform_fibre ρ ζ V hmV.stronglyMeasurable
    (C:=(Fintype.card I:ℝ)^2*(1+(1+(Fintype.card I:ℝ))*C)) ?_ ?_
  · filter_upwards [hL] with p hp
    have hYp : Measurable (fun z : Vec I×Vec I => Y (p,z)) := hY.comp (measurable_const.prodMk measurable_id)
    have hI := (fibreQ_L1 μ ha hr p hp.1).1
    rw [←hp.2.2] at hI
    exact Integrable.smul (χ p) (hI.comp_measurable hYp)
  · filter_upwards [hL] with p hp
    have hYp : Measurable (fun z : Vec I×Vec I => Y (p,z)) := hY.comp (measurable_const.prodMk measurable_id)
    have hI := (fibreQ_L1 μ ha hr p hp.1).2
    have hQm : Measurable (fun x => ‖fibreQ μ a r (p,x)‖) :=
      ((fibreQ_measurable μ ha hr).comp (measurable_const.prodMk measurable_id)).norm
    change (∫ z : Vec I×Vec I, ‖χ p • fibreQ μ a r (p,Y (p,z))‖ ∂ζ) ≤ _
    simp_rw [norm_smul,Real.norm_eq_abs (χ p),abs_of_nonneg (hB p).1]
    rw [integral_const_mul,← integral_map hYp.aemeasurable hQm.aestronglyMeasurable, hp.2.2]
    have hh : 0 ≤ ∫ x : Vec I, ‖fibreQ μ a r (p,x)‖ ∂heatLaw (gainPrior μ a p) ((r p)^2) :=
      integral_nonneg (fun x => norm_nonneg (fibreQ μ a r (p,x)))
    refine (mul_le_of_le_one_left hh (hB p).2).trans (hI.trans ?_)
    rw [div_eq_mul_inv]
    gcongr
    exact hp.2.1

end
end ColdStartV13.VisitGaussianFibreClock
