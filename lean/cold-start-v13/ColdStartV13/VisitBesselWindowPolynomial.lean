import ColdStartV13.VisitDerivativeBump
import ColdStartV13.VisitOUPositionPolynomial
import ColdStartV13.VisitShiftedDerivativeBudget
import ColdStartV13.PolynomialMoment
import ColdStartV13.ComparisonMomentStep

/-! Gaussian-tail/polynomial-growth suffices for the four moment inputs
of the actual retained Bessel window. No conditional or Bochner moment
is substituted by a premise in this transfer. -/
namespace ColdStartV13.VisitBesselWindowPolynomial
open MeasureTheory ProbabilityTheory Filter Set Finset Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitDerivativeBump (bumpLaw bumpLaw_supported bumpLaw_subprobability)
open ColdStartV13.VisitOUPositionPolynomial (observedPair_norm_le)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitShiftedDerivativeBudget (shifted_ou_time_and_noise)
open ColdStartV13.ExponentialSquareMoment
open ColdStartV13.PolynomialMoment
open scoped ENNReal
noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Ω" => (S×X)
local notation "Γ" => stdGaussian X

theorem retained_read_norm {t : ℝ} (ht : 0≤t) (z : Ω) :
    ‖retainedRead t z‖ ≤ 2*‖z‖ := by
  have h := observedPair_norm_le ht z.1.2 z.2
  change ‖(z.1.1,ColdStartV13.OUGradientBudget.observedPair t (z.1.2,z.2))‖ ≤ _
  simp only [Prod.norm_def] at h ⊢
  rw [max_le_iff]
  constructor
  · have h₁ := (le_max_left ‖z.1.1‖ ‖z.1.2‖).trans (le_max_left _ ‖z.2‖)
    nlinarith only [h₁,norm_nonneg z.2,le_max_right (max ‖z.1.1‖ ‖z.1.2‖) ‖z.2‖]
  · have h₂ := (le_max_right ‖z.1.1‖ ‖z.1.2‖).trans (le_max_left _ ‖z.2‖)
    linarith only [h,h₂,le_max_right (max ‖z.1.1‖ ‖z.1.2‖) ‖z.2‖]

variable [DecidableEq I]
set_option maxHeartbeats 750000 in
theorem actual_bessel_moments_of_polynomial (ν : Measure S) [IsProbabilityMeasure ν] (hν : HasMoment ν)
    {c a v : ℝ} (hc₀ : 0≤c) (hc₁ : c≤1/128) (ha : 10≤a) (hv : v∈Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) (g : ℝ→A→S→ℝ)
    (hGm : ∀ j, Measurable (fun q : ℝ×S => g q.1 j q.2))
    (hDm : ∀ j (i : I), Measurable (fun q : ℝ×S => readDerivative (g q.1) j i q.2))
    {C : ℝ} (hC : 0≤C) (n : ℕ)
    (hG : ∀ p∈Icc a (a+1), ∀ j y, ‖g p j y‖≤C*(1+‖y‖)^n)
    (hD : ∀ p∈Icc a (a+1), ∀ j (i : I) y, ‖readDerivative (g p) j i y‖≤C*(1+‖y‖)^n) :
    let ρ := bumpLaw a χ
    let t := ouPrecisionClock c v
    (∀ᵐ p ∂ρ, ∀ j, MemLp (g p j) 2 (retainedLower ν (t p))) ∧
    (∀ᵐ p ∂ρ, ∀ j i, Integrable (fun z : Ω => readDerivative (g p) j i (retainedRead (t p) z)) (ν.prod Γ)) ∧
    (∀ k : A×I, MemLp (fun q : ℝ×S => windowDerivative g c v q.1 k q.2) 2 (ρ.prod ν)) ∧
    Integrable (fun p => ∫ y, ∑ j, (g p j y)^2 ∂retainedLower ν (t p)) ρ := by
  intro ρ t
  let μ := ν.prod Γ
  have hρ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  have hμ : HasMoment μ := ColdStartV13.ComparisonMomentStep.prod_hasMoment hν (of_gaussian Γ)
  have hSupport : ∀ᵐ p ∂ρ, p∈Icc a (a+1) := bumpLaw_supported a χ
  have hPos (p : ℝ) (hp : p∈Icc a (a+1)) : 0≤t p :=
    (shifted_ou_time_and_noise hc₀ hc₁ ha hp hv).1.le
  have hTm : Measurable t := by
    unfold t ouPrecisionClock ColdStartV13.VisitSparePrecisionSpeed.spareLogGain
      ColdStartV13.VisitSparePrecisionSpeed.spareVariance
    fun_prop
  let F := fun q : ℝ×Ω => (q.1,retainedRead (t q.1) q.2)
  have hFm : Measurable F :=
    measurable_fst.prodMk (retainedRead_measurable.comp ((hTm.comp measurable_fst).prodMk measurable_snd))
  have hNorm (p : ℝ) (hp : p∈Icc a (a+1)) (j : A) :
      MemLp (g p j) 2 (retainedLower ν (t p)) := by
    apply memLp_two_of_growth
      (map_of_linear_growth (retainedRead_fixed_measurable (t p)) hμ (C:=2) (fun z =>
        (retained_read_norm (hPos p hp) z).trans (by linarith)))
      ((hGm j).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable n
    exact ae_of_all _ (hG p hp j)
  let B := C*(2:ℝ)^n
  have hB : 0≤B := by unfold B; positivity
  have hgrowth (p : ℝ) (hp : p∈Icc a (a+1)) (z : Ω) :
      C*(1+‖retainedRead (t p) z‖)^n ≤ B*(1+‖z‖)^n := by
    have hh := retained_read_norm (hPos p hp) z
    have hh₂ := pow_le_pow_left₀ (by positivity : 0≤1+‖retainedRead (t p) z‖)
      (by linarith only [hh] : 1+‖retainedRead (t p) z‖≤2*(1+‖z‖)) n
    rw [mul_pow] at hh₂
    exact (mul_le_mul_of_nonneg_left hh₂ hC).trans_eq (by unfold B; ring)
  have hDer (p : ℝ) (hp : p∈Icc a (a+1)) (j : A) (i : I) :
      Integrable (fun z : Ω => readDerivative (g p) j i (retainedRead (t p) z)) μ :=
    integrable_of_growth hμ
      (((hDm j i).comp (measurable_const.prodMk (retainedRead_fixed_measurable (t p)))).aestronglyMeasurable)
      n (ae_of_all _ fun z => (hD p hp j i (retainedRead (t p) z)).trans (hgrowth p hp z))
  let Cg := ∫ z : X, (1+‖z‖)^n ∂Γ
  have hCg : Integrable (fun z : X => (1+‖z‖)^n) Γ :=
    integrable_one_add_norm_pow (of_gaussian Γ) n
  have hWindow (p : ℝ) (hp : p∈Icc a (a+1)) (k : A×I) (y : S) :
       ‖windowDerivative g c v p k y‖≤(B*Cg)*(1+‖y‖)^n := by
    unfold windowDerivative
    refine (norm_integral_le_of_norm_le (hCg.const_mul (B*(1+‖y‖)^n))
      (ae_of_all _ fun z => ?_)).trans_eq ?_
    · refine (hD p hp k.1 k.2 (retainedRead (t p) (y,z))).trans ((hgrowth p hp (y,z)).trans ?_)
      have hh : 1+‖(y,z)‖≤(1+‖y‖)*(1+‖z‖) := by
        rw [Prod.norm_def]
        have h : max ‖y‖ ‖z‖≤‖y‖+‖z‖ :=
          max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
        nlinarith only [h,mul_nonneg (norm_nonneg y) (norm_nonneg z)]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh n) hB).trans_eq (by
        unfold B
        rw [mul_pow]
        ring)
    · rw [integral_const_mul]
      unfold Cg
      ring
  have hpΩ : ∀ᵐ q : ℝ×Ω ∂ρ.prod μ, q.1∈Icc a (a+1) :=
    (measurePreserving_fst (μ:=ρ) (ν:=μ)).quasiMeasurePreserving.ae hSupport
  have hpS : ∀ᵐ q : ℝ×S ∂ρ.prod ν, q.1∈Icc a (a+1) :=
    (measurePreserving_fst (μ:=ρ) (ν:=ν)).quasiMeasurePreserving.ae hSupport
  refine ⟨hSupport.mono hNorm, hSupport.mono hDer,?_,?_⟩
  · intro k
    have hM : StronglyMeasurable (fun q : ℝ×S => windowDerivative g c v q.1 k q.2) := by
      let G := fun q : (ℝ×S)×X => (q.1.1,(q.1.2,q.2))
      have hg : Measurable G := (measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
      let D := fun (q : ℝ×S) (z : X) => readDerivative (g q.1) k.1 k.2 (retainedRead (t q.1) (q.2,z))
      have hD : StronglyMeasurable (Function.uncurry D) :=
        ((hDm k.1 k.2).comp (hFm.comp hg)).stronglyMeasurable
      exact hD.integral_prod_right
    apply (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mpr
    refine (((integrable_one_add_norm_pow hν (n+n)).const_mul ((B*Cg)^2)).comp_snd ρ).mono'
      (hM.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [hpS] with q hq
    change ‖‖windowDerivative g c v q.1 k q.2‖^2‖ ≤ (B*Cg)^2*(1+‖q.2‖)^(n+n)
    rw [Real.norm_of_nonneg (sq_nonneg _),pow_add]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hWindow q.1 hq k q.2) 2).trans_eq (by ring)
  · let G := fun q : ℝ×Ω => ∑ j, (g q.1 j (retainedRead (t q.1) q.2))^2
    have hI : Integrable G (ρ.prod μ) := by
      apply integrable_finsetSum
      intro j _
      refine (((integrable_one_add_norm_pow hμ (n+n)).const_mul (B^2)).comp_snd ρ).mono'
        ((((hGm j).comp hFm).pow_const 2).aestronglyMeasurable) ?_
      filter_upwards [hpΩ] with q hq
      change ‖(g q.1 j (retainedRead (t q.1) q.2))^2‖ ≤ B^2*(1+‖q.2‖)^(n+n)
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_add]
      have hH := (hG q.1 hq j (retainedRead (t q.1) q.2)).trans (hgrowth q.1 hq q.2)
      have hh := pow_le_pow_left₀ (norm_nonneg _) hH 2
      simp only [Real.norm_eq_abs,sq_abs] at hh
      exact hh.trans_eq (by ring)
    refine hI.integral_prod_left.congr (ae_of_all _ fun p => ?_)
    have hh : AEStronglyMeasurable (fun y => ∑ j, (g p j y)^2) (retainedLower ν (t p)) :=
      (Finset.measurable_sum _ fun j _ =>
        (((hGm j).comp (measurable_const.prodMk measurable_id)).pow_const 2)).aestronglyMeasurable
    exact (integral_map (retainedRead_fixed_measurable (t p)).aemeasurable hh).symm

end
end ColdStartV13.VisitBesselWindowPolynomial

