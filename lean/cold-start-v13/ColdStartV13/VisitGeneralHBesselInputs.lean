import ColdStartV13.VisitGeneralHWindow
import ColdStartV13.VisitActualWindowBesselPriceInputs
namespace ColdStartV13.VisitGeneralHBesselInputs
open ColdStartV13.VisitGeneralHWindow (wd)
open ColdStartV13.VisitBesselWindowPolynomial (retained_read_norm)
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

variable [DecidableEq I]
set_option maxHeartbeats 750000 in
theorem polynomial_moments (ν : Measure S) [IsProbabilityMeasure ν] (hν : HasMoment ν)
    (t : ℝ→ℝ) {a : ℝ} (ht : Measurable t) (hPos : ∀p∈Icc a (a+1),0≤t p)
    (χ : ℝ→ℝ) (hχ : ∀ p,χ p≤1) (g : ℝ→A→S→ℝ)
    (hGm : ∀ j, Measurable (fun q : ℝ×S => g q.1 j q.2))
    (hDm : ∀ j (i : I), Measurable (fun q : ℝ×S => readDerivative (g q.1) j i q.2))
    {C : ℝ} (hC : 0≤C) (n : ℕ)
    (hG : ∀ p∈Icc a (a+1), ∀ j y, ‖g p j y‖≤C*(1+‖y‖)^n)
    (hD : ∀ p∈Icc a (a+1), ∀ j (i : I) y, ‖readDerivative (g p) j i y‖≤C*(1+‖y‖)^n) :
    let ρ := bumpLaw a χ
    (∀ᵐ p ∂ρ, ∀ j, MemLp (g p j) 2 (retainedLower ν (t p))) ∧
    (∀ᵐ p ∂ρ, ∀ j i, Integrable (fun z : Ω => readDerivative (g p) j i (retainedRead (t p) z)) (ν.prod Γ)) ∧
    (∀ k : A×I, MemLp (fun q : ℝ×S => wd g t q.1 k q.2) 2 (ρ.prod ν)) ∧
    Integrable (fun p => ∫ y, ∑ j, (g p j y)^2 ∂retainedLower ν (t p)) ρ := by
  intro ρ
  let μ := ν.prod Γ
  have hρ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  have hμ : HasMoment μ := ColdStartV13.ComparisonMomentStep.prod_hasMoment hν (of_gaussian Γ)
  have hSupport : ∀ᵐ p ∂ρ, p∈Icc a (a+1) := bumpLaw_supported a χ
  let hTm := ht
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
       ‖wd g t p k y‖≤(B*Cg)*(1+‖y‖)^n := by
    unfold wd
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
    have hM : StronglyMeasurable (fun q : ℝ×S => wd g t q.1 k q.2) := by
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
    change ‖‖wd g t q.1 k q.2‖^2‖ ≤ (B*Cg)^2*(1+‖q.2‖)^(n+n)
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

open MeasureTheory ProbabilityTheory Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitDerivativeBump (bumpLaw)
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.VisitPositionBesselMark (marks)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitAdjointPhysicalMark (physical_mark_polynomial physical_mark_measurable)
open ColdStartV13.VisitBesselWindowPolynomial (actual_bessel_moments_of_polynomial)
open scoped ContDiff

noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => X × X
local notation "Ω" => S × X
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

theorem source_moments (ν : Measure S) [IsProbabilityMeasure ν] (hν : HasMoment ν)
    (t : ℝ→ℝ) {a : ℝ} (ht : Measurable t) (hPos : ∀p∈Icc a (a+1),0≤t p) (χ : ℝ → ℝ) (hχ : ∀ p, χ p ≤ 1)
    (M : X → X →L[ℝ] X) (w : ℝ → S → X) (hM : Continuous M)
    (hW : ∀ p, ContDiff ℝ 2 (w p))
    (h0m : Measurable (fun q : ℝ × S => w q.1 q.2))
    (h1m : Measurable (fun q : ℝ × S => fderiv ℝ (w q.1) q.2))
    (h2m : Measurable (fun q : ℝ × S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0 ≤ CM) (hCW : 0 ≤ CW)
    (hMG : ∀ x, ‖M x‖ ≤ CM*(1+‖x‖)^nM)
    (hWG : ∀ p ∈ Icc a (a+1), ∀ z : S,
      ‖w p z‖ ≤ CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w p) z‖ ≤ CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖ ≤ CW*(1+‖z‖)^nW) :
    let ρ := bumpLaw a χ
    let g := marks M w
    (∀ᵐ p ∂ρ, ∀ j, MemLp (g p j) 2 (retainedLower ν (t p))) ∧
    (∀ᵐ p ∂ρ, ∀ j i, Integrable (fun z : Ω =>
      readDerivative (g p) j i (retainedRead (t p) z)) (ν.prod Γ)) ∧
    (∀ k : Mark × I, MemLp (fun q : ℝ × S => wd g t q.1 k q.2) 2 (ρ.prod ν)) ∧
    Integrable (fun p => ∫ y, ∑ j, (g p j y)^2 ∂retainedLower ν (t p)) ρ := by
  have iOf : Mark → I := Sum.elim id Prod.fst
  have hGm (j : Mark) : Measurable (fun q : ℝ × S => marks M w q.1 j q.2) :=
    (physical_mark_measurable M w hM hW h0m h1m h2m j (iOf j)).1
  have hDm (j : Mark) (i : I) : Measurable (fun q : ℝ × S =>
      readDerivative (marks M w q.1) j i q.2) :=
    (physical_mark_measurable M w hM hW h0m h1m h2m j i).2
  apply polynomial_moments ν hν t ht hPos χ hχ (marks M w) hGm hDm
    (C:=((1+CM)*CW)) (by positivity) (nM+nW)
  · intro p hp j z
    obtain ⟨h0,h1,h2⟩ := hWG p hp z
    exact (physical_mark_polynomial M w p z (hW p) j (iOf j) nM nW hCM hCW
      (hMG z.1) h0 h1 h2).1
  · intro p hp j i z
    obtain ⟨h0,h1,h2⟩ := hWG p hp z
    exact (physical_mark_polynomial M w p z (hW p) j i nM nW hCM hCW
      (hMG z.1) h0 h1 h2).2

end
open private actual_mark_integrals_measurable from ColdStartV13.VisitActualBesselPriceInputs
open MeasureTheory ProbabilityTheory Set Filter Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitAdjointPhysicalMoments (actual_source_bessel_moments)
open scoped ENNReal ContDiff
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

theorem price_inputs (μ : Measure S) [IsProbabilityMeasure μ] (hμ : HasMoment μ)
    (t : ℝ→ℝ) {a : ℝ} (ht : Measurable t) (hPos : ∀p∈Icc a (a+1),0≤t p)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : X → X →L[ℝ] X) (hM : Continuous M) (G : ℝ → S → ℝ)
    (hG : ∀ p, ContDiff ℝ 2 (G p))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0≤CM) (hCW : 0≤CW)
    (hMG : ∀ x, ‖M x‖≤CM*(1+‖x‖)^nM) :
    let w := fun p => momScore (G p)
    let B := bumpLaw a χ
    let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    (∀ p, ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖w p z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤CW*(1+‖z‖)^nW) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j i, Integrable (fun z : S×X =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) ∧
    (∀ k : Mark×I, MemLp (fun q : ℝ×S => wd (marks M w) t q.1 k q.2) 2
      (B.prod μ)) ∧
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o
      ∂retainedLower μ (t p)) B ∧
    Integrable (fun p => χ p*H p) ρ ∧ Integrable (fun p => χ p*Q p) ρ := by
  intro w B ρ H Q hW h0 h1 h2 hWG
  obtain ⟨hHm,hQm⟩ := actual_mark_integrals_measurable μ G M t hG ht hM h0 h1
  have he (p : ℝ) (z : S) : ∑ j : Mark, (marks M w p j z)^2 =
      ‖M z.1 (w p z)‖^2+mixedEnergy (G p) z := mark_energy M w p z
  obtain ⟨hN,hD,hK,hI⟩ := source_moments μ hμ t ht hPos χ
    (fun p => (hχ p).2) M w hM hW h0 h1 h2 nM nW hCM hCW hMG hWG
  obtain ⟨hN1,_,_,hI1⟩ := source_moments μ hμ t ht hPos
    (fun _ => (1:ℝ)) (fun _ => le_rfl) M w hM hW h0 h1 h2 nM nW hCM hCW hMG hWG
  have hb1 : bumpLaw a (fun _ => 1) = ρ := by
    unfold bumpLaw
    rw [show (fun _ : ℝ => ENNReal.ofReal (1:ℝ)) = (1 : ℝ → ℝ≥0∞) from funext fun _ => ENNReal.ofReal_one]
    exact withDensity_one
  rw [hb1] at hN1 hI1
  simp_rw [he] at hI hI1
  have hMixed (p : ℝ) (z : S) : 0 ≤ mixedEnergy (G p) z :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFibre : ∀ᵐ p ∂ρ, Integrable (fun o => ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o)
      (retainedLower μ (t p)) := by
    filter_upwards [hN1] with p hp
    have hSum := integrable_finsetSum Finset.univ (fun j _ => (hp j).integrable_sq)
    simpa only [he] using hSum
  have hQF : ∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p)) := by
    filter_upwards [hFibre] with p hp
    have hsm : Measurable (mixedEnergy (G p)) := by
      unfold mixedEnergy posDeriv
      apply Finset.measurable_sum
      intro i _
      exact (((ContinuousLinearMap.apply ℝ X (posDir i)).continuous.comp
        (((hW p).fderiv_right (m:=1) (by norm_num)).continuous)).norm).measurable.pow_const 2
    refine hp.mono' hsm.aestronglyMeasurable (.of_forall fun o => ?_)
    rw [Real.norm_of_nonneg (hMixed p o)]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hBnd : ∀ᵐ p ∂ρ, χ p*H p ≤ (∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o ∂retainedLower μ (t p)) ∧
      χ p*Q p ≤ (∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o ∂retainedLower μ (t p)) := by
    filter_upwards [hFibre] with p hp
    have hh : 0≤H p := integral_nonneg fun _ => sq_nonneg _
    have hq : 0≤Q p := integral_nonneg (hMixed p)
    exact ⟨(mul_le_of_le_one_left hh (hχ p).2).trans
      (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hp
        (.of_forall fun o => le_add_of_nonneg_right (hMixed p o))),
      (mul_le_of_le_one_left hq (hχ p).2).trans
      (integral_mono_of_nonneg (.of_forall (hMixed p)) hp
        (.of_forall fun o => le_add_of_nonneg_left (sq_nonneg _)))⟩
  refine ⟨hQF,hN,hD,hK,hI,
    hI1.mono' (hχM.mul hHm).aestronglyMeasurable ?_,
    hI1.mono' (hχM.mul hQm).aestronglyMeasurable ?_⟩
  · filter_upwards [hBnd] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (hχ p).1 (integral_nonneg fun _ => sq_nonneg _))]
    exact hp.1
  · filter_upwards [hBnd] with p hp
    rw [Real.norm_of_nonneg (mul_nonneg (hχ p).1 (integral_nonneg (hMixed p)))]
    exact hp.2

end
open ColdStartV13.VisitActualClockWindowSupport
open ColdStartV13.VisitActualBesselPriceInputs
open MeasureTheory ProbabilityTheory Set Filter Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitPositionClockOUPrice (mixedEnergy)
open ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.VisitMomentumClock (ouPrecisionClock)
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitPositionBesselMark
open ColdStartV13.VisitRetainedDerivativeBudget (readDerivative)
open ColdStartV13.VisitDerivativeWindowBudget (windowDerivative)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitAdjointPhysicalMoments (actual_source_bessel_moments)
open scoped ENNReal ContDiff
noncomputable section
set_option maxHeartbeats 1600000
set_option maxSynthPendingDepth 20
set_option synthInstance.maxSize 1024
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X × X)
local notation "Mark" => I ⊕ (I × I)
local notation "Γ" => stdGaussian X

theorem window_inputs (μ : Measure S) [IsProbabilityMeasure μ] (hμ : HasMoment μ)
    (t : ℝ→ℝ) {a : ℝ} (ht : Measurable t) (hPos : ∀p∈Icc a (a+1),0≤t p)
    (χ : ℝ→ℝ) (hχM : Measurable χ) (hχ : ∀ p,0≤χ p ∧ χ p≤1)
    (M : X → X →L[ℝ] X) (hM : Continuous M) (G : ℝ → S → ℝ)
    (hG : ∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (G p))
    (nM nW : ℕ) {CM CW : ℝ} (hCM : 0≤CM) (hCW : 0≤CW)
    (hMG : ∀ x, ‖M x‖≤CM*(1+‖x‖)^nM) :
    let w := fun p => momScore (G p)
    let B := bumpLaw a χ
    let ρ := (volume : Measure ℝ).restrict (Icc a (a+1))
    let H := fun p => ∫ o, ‖M o.1 (w p o)‖^2 ∂retainedLower μ (t p)
    let Q := fun p => ∫ o, mixedEnergy (G p) o ∂retainedLower μ (t p)
    (∀ p ∈ Icc a (a+1), ContDiff ℝ 2 (w p)) →
    Measurable (fun q : ℝ×S => w q.1 q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2) →
    Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) →
    (∀ p∈Icc a (a+1), ∀ z : S, ‖w p z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (w p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤CW*(1+‖z‖)^nW) →
    (∀ᵐ p ∂ρ, Integrable (mixedEnergy (G p)) (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j, MemLp (marks M w p j) 2 (retainedLower μ (t p))) ∧
    (∀ᵐ p ∂B, ∀ j i, Integrable (fun z : S×X =>
      readDerivative (marks M w p) j i (retainedRead (t p) z)) (μ.prod Γ)) ∧
    (∀ k : Mark×I, MemLp (fun q : ℝ×S => wd (marks M w) t q.1 k q.2) 2
      (B.prod μ)) ∧
    Integrable (fun p => ∫ o, ‖M o.1 (w p o)‖^2+mixedEnergy (G p) o
      ∂retainedLower μ (t p)) B ∧
    Integrable (fun p => χ p*H p) ρ ∧ Integrable (fun p => χ p*Q p) ρ := by
  intro w B ρ H Q hW h0 h1 h2 hWG
  let G' : ℝ → S → ℝ := fun p => G (clipPrecision a p)
  let w' : ℝ → S → X := fun p => w (clipPrecision a p)
  let F : ℝ × S → ℝ × S := fun q => (clipPrecision a q.1,q.2)
  have hF : Measurable F := ((clipPrecision_measurable a).comp measurable_fst).prodMk measurable_snd
  have h0' : Measurable (fun q : ℝ×S => w' q.1 q.2) := by
    change Measurable ((fun q : ℝ×S => w q.1 q.2) ∘ F)
    exact h0.comp hF
  have h1' : Measurable (fun q : ℝ×S => fderiv ℝ (w' q.1) q.2) := by
    change Measurable ((fun q : ℝ×S => fderiv ℝ (w q.1) q.2) ∘ F)
    exact h1.comp hF
  have h2' : Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w' q.1)) q.2) := by
    change Measurable ((fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2) ∘ F)
    exact h2.comp hF
  have hG' (p : ℝ) : ContDiff ℝ 2 (G' p) := hG (clipPrecision a p) (clipPrecision_mem a p)
  have hW' (p : ℝ) : ContDiff ℝ 2 (w' p) := hW (clipPrecision a p) (clipPrecision_mem a p)
  have hGrowth' (p : ℝ) (_hp : p∈Icc a (a+1)) (z : S) :
      ‖w' p z‖≤CW*(1+‖z‖)^nW ∧ ‖fderiv ℝ (w' p) z‖≤CW*(1+‖z‖)^nW ∧
      ‖fderiv ℝ (fderiv ℝ (w' p)) z‖≤CW*(1+‖z‖)^nW :=
    hWG (clipPrecision a p) (clipPrecision_mem a p) z
  obtain ⟨hQF,hN,hD,hK,hI,hH,hQ⟩ := @price_inputs I _ _ μ _ hμ t a ht hPos χ hχM hχ M hM G'
    hG' nM nW CM CW hCM hCW hMG hW' h0' h1' h2' hGrowth'
  have hb : ∀ᵐ p ∂B, p∈Icc a (a+1) := bumpLaw_supported a χ
  have hr : ∀ᵐ p ∂ρ, p∈Icc a (a+1) := ae_restrict_mem measurableSet_Icc
  have he (p : ℝ) (hp : p∈Icc a (a+1)) : G' p = G p := congrArg G (clipPrecision_eq hp)
  have hm (p : ℝ) (hp : p∈Icc a (a+1)) : marks M (fun z => momScore (G' z)) p = marks M w p := by
    change marks M w (clipPrecision a p) = marks M w p
    rw [clipPrecision_eq hp]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hQF,hr] with p h hp
    simpa only [he p hp] using h
  · filter_upwards [hN,hb] with p h hp
    simpa only [hm p hp] using h
  · filter_upwards [hD,hb] with p h hp
    simpa only [hm p hp] using h
  · intro k
    apply (hK k).ae_eq
    have hz := (measurePreserving_fst (μ:=B) (ν:=μ)).quasiMeasurePreserving.ae hb
    filter_upwards [hz] with z hz
    simp only [wd,hm z.1 hz]
  · apply hI.congr
    filter_upwards [hb] with p hp
    simp only [he p hp]
    rfl
  · apply hH.congr
    filter_upwards [hr] with p hp
    simp only [he p hp]
    rfl
  · apply hQ.congr
    filter_upwards [hr] with p hp
    simp only [he p hp]
    rfl

end
end ColdStartV13.VisitGeneralHBesselInputs
#print axioms ColdStartV13.VisitGeneralHBesselInputs.window_inputs
