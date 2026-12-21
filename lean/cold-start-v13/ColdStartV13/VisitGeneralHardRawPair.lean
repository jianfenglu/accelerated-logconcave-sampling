import ColdStartV13.VisitHardRawDivergence
import ColdStartV13.VisitHardAdjointCommute
import ColdStartV13.VisitHardPolynomialInputs
import ColdStartV13.VisitHardAdjointPairInt
import ColdStartV13.VisitHardFibreGrowth

namespace ColdStartV13.VisitGeneralHardRawPair
open MeasureTheory ProbabilityTheory Set Real InnerProductSpace Finset ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardAdjointCommute ColdStartV13.VisitHardPolynomialInputs
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitProjectedHardWindow (lowerDiv)
open ColdStartV13.ExponentialSquareMoment
open private starL from ColdStartV13.VisitActualGramField
open scoped RealInnerProductSpace MeasureTheory ProbabilityTheory Gradient
noncomputable section
set_option maxSynthPendingDepth 16
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 270000

variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X
local notation "Op" => (X→L[ℝ]X)
local notation "DOp" => (X→L[ℝ]Op)
local notation "Bim" => ((Op×DOp)→L[ℝ]Y)

open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMomentumClock
open ColdStartV13.VisitClockPositionEnvelope
open ColdStartV13.VisitShiftedDerivativeBudget
open ColdStartV13.VisitOUPositionPolynomial (observedPair_norm_le)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)

open ColdStartV13.VisitHardRawDivergence
theorem raw_L2 {Z : Type*} [NormedAddCommGroup Z]
    (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    {a : ℝ} (t : ℝ→ℝ) (htP : ∀ p∈Icc a (a+1), 0≤t p)
    (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (T : ℝ→S→Z) (n : ℕ) {C : ℝ} (hC : 0≤C)
    (hG : ∀p∈Icc a (a+1), ∀z, ‖T p z‖≤C*(1+‖z‖)^n) :
    let read := fun p (q : S×X) => (q.1.1,OUGradientBudget.observedPair (t p) (q.1.2,q.2))
    let ρ := bumpLaw a χ
    AEStronglyMeasurable (fun s : ℝ×(S×X) => T s.1 (read s.1 s.2)) (ρ.prod (μ.prod Γ)) →
    MemLp (fun s : ℝ×(S×X) => T s.1 (read s.1 s.2)) 2 (ρ.prod (μ.prod Γ)) := by
  intro read ρ hM
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  let H := fun q : S×X => (C*2^n)*(1+‖q‖)^n
  have hMom' : HasMoment (μ.prod Γ) := prod_hasMoment hMom std_hasMoment
  have hL : MemLp H 2 (μ.prod Γ) := PolynomialMoment.memLp_two_of_growth hMom' (by fun_prop) n (C:=C*2^n)
    (ae_of_all _ fun q => by dsimp only [H]; rw [Real.norm_of_nonneg (by positivity)])
  have hi : ∀ᵐ s : ℝ×(S×X) ∂ρ.prod (μ.prod Γ), s.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=μ.prod Γ)).ae (bumpLaw_supported a χ)
  apply (memLp_two_iff_integrable_sq_norm hM).2
  have hh := ((hL.integrable_norm_pow (p:=2) (by norm_num)).comp_snd ρ)
  apply hh.mono' (hM.norm.pow 2)
  filter_upwards [hi] with s hs
  let z := s.2
  have ht := htP _ hs
  have ho := observedPair_norm_le ht z.1.2 z.2
  have hx : ‖z.1.1‖≤‖z‖ := (norm_fst_le z.1).trans (norm_fst_le z)
  have hy : ‖z.1.2‖≤‖z‖ := (norm_snd_le z.1).trans (norm_fst_le z)
  have hz : ‖z.2‖≤‖z‖ := norm_snd_le z
  have hr : ‖read s.1 z‖≤2*‖z‖ := by
    change max ‖z.1.1‖ ‖OUGradientBudget.observedPair (t s.1) (z.1.2,z.2)‖ ≤ _
    exact max_le (by linarith [norm_nonneg z]) (by linarith)
  have hBase : 1+‖read s.1 z‖≤2*(1+‖z‖) := by linarith
  have hB := (hG s.1 hs (read s.1 z)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hBase n) hC)
  rw [mul_pow,←mul_assoc] at hB
  change ‖(‖T s.1 (read s.1 z)‖^2 : ℝ)‖≤‖H z‖^2
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (by dsimp [H]; positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB 2
theorem raw_adjoint_pair (μ : Measure S) [IsProbabilityMeasure μ] (hMom : HasMoment μ)
    (J : X→ℝ) (N : X→Y→L[ℝ]X) (hJ : C1Poly J) (hN : C1Poly N)
    (w : ℝ→S→X) {a : ℝ} (t : ℝ→ℝ) (htM : Measurable t) (htP : ∀ p∈Icc a (a+1), 0≤t p) (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1) (F : S→Y) (hf : MemLp F 2 μ)
    (hW : ∀ p∈Icc a (a+1), ContDiff ℝ 2 (w p))
    (h₁ : Measurable (fun s : ℝ×S => fderiv ℝ (w s.1) s.2))
    (h₂ : Measurable (fun s : ℝ×S => fderiv ℝ (fderiv ℝ (w s.1)) s.2))
    (n : ℕ) {D : ℝ} (hD : 0≤D)
    (h : ∀ p∈Icc a (a+1), ∀z, ‖fderiv ℝ (w p) z‖≤D*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) z‖≤D*(1+‖z‖)^n) :
    let ρ := bumpLaw a χ
    let read := fun p (q : S×X) => (q.1.1,OUGradientBudget.observedPair (t p) (q.1.2,q.2))
    Integrable (fun s : ℝ×(S×X) => ⟪lowerDiv J N w s.1 (read s.1 s.2),F s.2.1⟫_ℝ) (ρ.prod (μ.prod Γ)) := by
  intro ρ read
  let _ : IsFiniteMeasure ρ := (bumpLaw_subprobability a χ hχ).1
  let z := fun s : ℝ×(S×X) => (s.1,read s.1 s.2)
  have hz : Measurable z := by
    dsimp only [z,read,OUGradientBudget.observedPair,OUIntegratedMark.clock]
    fun_prop
  obtain ⟨C,hC,m,hP⟩ := observedJet_poly J N hJ hN w a n hD h
  have hi := raw_L2 μ hMom t htP χ hχ (observedJet J N w) m hC hP
    (((observedJet_meas J N hJ hN w h₁ h₂).comp hz).aestronglyMeasurable)
  have hF : MemLp (fun s : ℝ×(S×X) => F s.2.1) 2 (ρ.prod (μ.prod Γ)) :=
    (hf.comp_fst Γ).comp_snd ρ
  have hin := (Measure.quasiMeasurePreserving_fst (μ:=ρ) (ν:=μ.prod Γ)).ae (bumpLaw_supported a χ)
  apply (VisitAdjointHilbertPair.inner_pair_energy _ _ _ hi hF).1.congr
  filter_upwards [hin] with s hs
  rw [observedJet_eq _ _ hN.1.differentiable_one _ _ (hW _ hs)]
end
end ColdStartV13.VisitGeneralHardRawPair
#print axioms ColdStartV13.VisitGeneralHardRawPair.raw_adjoint_pair
