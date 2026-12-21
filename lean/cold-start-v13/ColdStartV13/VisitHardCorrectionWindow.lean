import ColdStartV13.VisitHardCorrection
import ColdStartV13.VisitSelectedMomentumQ
import ColdStartV13.VisitAdjointHilbertPair

namespace ColdStartV13.VisitHardCorrectionWindow
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitPositionClockMarker ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitHardCorrection
open scoped RealInnerProductSpace ENNReal Gradient
noncomputable section
variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => X×X

/-- Integrate a variable Cauchy-Schwarz price without a supremum over
retained variables (the two price integrals are kept separate). -/
theorem sqrt_budget {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B U : Ω→ℝ) (hm : AEStronglyMeasurable U μ) (ha : Integrable A μ) (hb : Integrable B μ)
    (ha₀ : ∀ᵐ z ∂μ, 0≤A z) (hb₀ : ∀ᵐ z ∂μ, 0≤B z)
    (hu : ∀ᵐ z ∂μ, |U z|≤√(A z)*√(B z)) :
    Integrable U μ ∧ (∫ z, |U z| ∂μ) ≤ √(∫ z,A z ∂μ)*√(∫ z,B z ∂μ) := by
  have sq (C : Ω→ℝ) (hn : ∀ᵐ z ∂μ, 0≤C z) :
      (fun z => ‖√(C z)‖^2) =ᵐ[μ] C :=
    hn.mono fun z hz => by dsimp only; rw [Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hz]
  have ht (C : Ω→ℝ) (hci : Integrable C μ) (hn : ∀ᵐ z ∂μ,0≤C z) :
      MemLp (fun z => √(C z)) 2 μ :=
    (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hci.aestronglyMeasurable)).2
      (hci.congr (sq C hn).symm)
  have ca := ht A ha ha₀
  have cb := ht B hb hb₀
  have hX := (ca.integrable_mul cb).mono' hm hu
  have hI := (VisitAdjointHilbertPair.inner_pair_energy μ (fun z => √(A z)) (fun z => √(B z)) ca cb).2
  simp only [Real.inner_apply] at hI
  rw [integral_congr_ae (sq A ha₀),integral_congr_ae (sq B hb₀)] at hI
  exact ⟨hX,(integral_mono_ae hX.abs (ca.integrable_mul cb) hu).trans ((le_abs_self _).trans hI)⟩

def jac {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (F : X→Z) (x : X) : ℝ :=
  ∑ j, ‖fderiv ℝ F x (basisDir j)‖^2

theorem jac_nonneg {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (g : X→Z) (x : X) :
    0 ≤ jac g x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem jac_contraction (T : Y→L[ℝ]X) (hT : ‖T‖≤1) (f : X→Y) (hf : Differentiable ℝ f) (x : X) :
    jac (fun o => T (f o)) x ≤ jac f x := by
  unfold jac
  have hd := (T.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv
  change fderiv ℝ (fun o => T (f o)) x = _ at hd
  rw [hd]
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) ((T.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hT)) 2

set_option maxHeartbeats 500000 in
/-- True precision × retained-position correction: no common conditional
bound and no spectral multiplier. The right side is precisely the two
(unshifted) position/test OU value + derivative budgets; the N factor is
a contraction on both occurrences. -/
theorem physical_correction_window (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ) (v c : ℝ)
    (hc : 0≤c) (hc' : c≤1/128) (π₀ : Measure (ℝ×X)) (N : X→Y→L[ℝ]X)
    (hN : ∀ x, ‖N x‖≤1) (f : ℝ→S→Y) :
    let L := fun p => Function.uncurry (relativeJointLog κ A (exp (-ouPrecisionClock c v p)*absoluteGain c v))
    let U := fun p x o => posScore (L p) (x,o)
    let Q := fun p x o => momentumBlock (momScore (L p)) (x,o)
    let ρ := fun p x => physicalMomentumLaw (κ x) c p
    let F := fun p x o => f p (x,o)
    let NF := fun p x o => N x (F p x o)
    let B := fun (s : ℝ×X) => ∫ o, |⟪NF s.1 s.2 o,Q s.1 s.2 o (U s.1 s.2 o)⟫_ℝ| ∂ρ s.1 s.2
    let PF := fun (s : ℝ×X) => (1+4*v)*(∫ o, ‖F s.1 s.2 o‖^2 ∂ρ s.1 s.2)+
      ∫ o, jac (F s.1 s.2) o ∂ρ s.1 s.2
    let PU := fun (s : ℝ×X) => (1+4*v)*(∫ o, ‖U s.1 s.2 o‖^2 ∂ρ s.1 s.2)+
      ∫ o, jac (U s.1 s.2) o ∂ρ s.1 s.2
    (∀ᵐ s ∂π₀, 10≤s.1 ∧ s.1≤v ∧ ContDiff ℝ 2 (L s.1) ∧ ContDiff ℝ 2 (F s.1 s.2) ∧
      ContDiff ℝ 2 (U s.1 s.2) ∧ Integrable (fun o => ‖F s.1 s.2 o‖^2) (ρ s.1 s.2) ∧
      Integrable (jac (F s.1 s.2)) (ρ s.1 s.2) ∧
      ∀ T∈({NF s.1 s.2,U s.1 s.2} : Set (X→X)),
        Integrable (fun o => ⟪T o,Q s.1 s.2 o (T o)⟫_ℝ) (ρ s.1 s.2) ∧
        Integrable (fun o => ‖T o‖^2) (ρ s.1 s.2) ∧ Integrable (jac T) (ρ s.1 s.2)) →
    AEStronglyMeasurable B π₀ → Integrable PF π₀ → Integrable PU π₀ →
    Integrable B π₀ ∧ (∫ s, B s ∂π₀) ≤ √(∫ s,PF s ∂π₀)*√(∫ s,PU s ∂π₀) := by
  intro L U Q ρ F NF B PF PU hS hM hPF hPU
  have hnB (s : ℝ×X) : 0 ≤ B s := integral_nonneg fun o => abs_nonneg _
  rw [show (fun s => B s) = (fun s => |B s|) from funext fun s => (abs_of_nonneg (hnB s)).symm]
  refine sqrt_budget π₀ PF PU B hM hPF hPU ?_ ?_ ?_
  · filter_upwards [hS] with s h
    have hfac : 0≤1+4*v := by linarith [h.1,h.2.1]
    dsimp only [PF]
    exact add_nonneg (mul_nonneg hfac (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg (fun o : X => jac_nonneg (F s.1 s.2) o))
  · filter_upwards [hS] with s h
    have hfac : 0≤1+4*v := by linarith [h.1,h.2.1]
    dsimp only [PU]
    exact add_nonneg (mul_nonneg hfac (integral_nonneg fun _ => sq_nonneg _))
      (integral_nonneg (fun o : X => jac_nonneg (U s.1 s.2) o))
  · filter_upwards [hS] with s h
    obtain ⟨hp,hv,hL,hf,hu,hFi,hFj,hi⟩ := h
    let p := s.1
    let x := s.2
    have hq := VisitSelectedMomentumQ.lower_joint_momentum_block κ A hc hc' hp hv hL x
    change ∀ o, Q p x o = _ at hq
    have hi' : ∀ T ∈ ({NF p x,U p x} : Set (X→X)), Integrable (fun o => ⟪T o,Q p x o (T o)⟫_ℝ) (ρ p x) ∧ Integrable (fun o => ‖T o‖^2) (ρ p x) ∧ Integrable (jac T) (ρ p x) := hi
    simp_rw [hq] at hi'
    have hC := physical_signed_correction (κ x) hc hc' hp (NF p x) (U p x)
      ((N x).contDiff.comp hf) hu hi'
    have hA := hi (NF p x) (by simp [p,x])
    have hU := hi (U p x) (by simp [p,x])
    let price := fun T : X→X => (1+4*p)*(∫ o, ‖T o‖^2 ∂ρ p x)+(∫ o, jac T o ∂ρ p x)
    have hcap : |B s| ≤ √(price (NF p x))*√(price (U p x)) := by
      rw [abs_of_nonneg (hnB s)]
      change (∫ o, |⟪NF p x o,Q p x o (U p x o)⟫_ℝ| ∂ρ p x) ≤ _
      simp_rw [hq]
      exact hC.2
    have hfac : 0≤1+4*p := by dsimp [p]; linarith
    have hfv : 1+4*p ≤ 1+4*v := by dsimp [p]; linarith
    have hnv : (∫ o, ‖NF p x o‖^2 ∂ρ p x) ≤ ∫ o, ‖F p x o‖^2 ∂ρ p x :=
      integral_mono hA.2.1 hFi (fun o => pow_le_pow_left₀ (norm_nonneg _) (((N x).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (hN x))) 2)
    have hnj := integral_mono hA.2.2 hFj
      (jac_contraction (N x) (hN x) (F p x) (hf.differentiable (by norm_num)))
    have pf : price (NF p x) ≤ PF s := add_le_add (mul_le_mul hfv hnv
      (integral_nonneg fun _ => sq_nonneg _) (hfac.trans hfv)) hnj
    have pu : price (U p x) ≤ PU s := add_le_add
      (mul_le_mul_of_nonneg_right hfv (integral_nonneg fun _ => sq_nonneg _)) (le_refl _)
    exact hcap.trans (mul_le_mul (sqrt_le_sqrt pf) (sqrt_le_sqrt pu) (sqrt_nonneg _) (sqrt_nonneg _))

end
end ColdStartV13.VisitHardCorrectionWindow
#print axioms ColdStartV13.VisitHardCorrectionWindow.physical_correction_window
