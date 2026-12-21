import ColdStartV13.VisitGeneralGainClock
import ColdStartV13.VisitHardActualLowerLaw
import ColdStartV13.VisitSpectralClockBudget
namespace ColdStartV13.VisitGeneralGainRegression
open MeasureTheory ProbabilityTheory Set Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGainFamilyPotential ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitHardSourceWindow ColdStartV13.VisitPositionMixedScore
open ColdStartV13.VisitRetainedLikelihoodBridge ColdStartV13.VisitSelectedMomentumQ
open ColdStartV13.VisitInterpolatedSelectedOperator ColdStartV13.VisitPositionClockMarker
open scoped RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "X" => V I
local notation "S" => (X×X)

/-- Actual conditional Gibbs/fibre matrix and regression for an arbitrary gain.
The input is only the paper's raw noise lower bound η/p ≤ 1−g². The p
parameter of GibbsSection is p/(2η), giving slope lower bound −p/η. -/
theorem source_section (κ : Kernel X X) [IsMarkovKernel κ] (A : X→ℝ) {p η g : ℝ}
    (hp : 0<p) (hη : 0<η) (hn : η/p≤1-g^2) (x : X) :
    let G := Function.uncurry (relativeJointLog κ A g)
    ContDiff ℝ 2 G → Nonempty (GibbsSection (gainLaw (κ x) g)
      (fun o => momentumBlock (momScore G) (x,o)) (p/(2*η))) := by
  intro G hG
  have hn' : 0<1-g^2 := (div_pos hη hp).trans_le hn
  let W := gainPotential (κ x) g
  have hw : ContDiff ℝ 2 W := gainPotential_contDiff _ hn'
  obtain ⟨hi,hl⟩ := gainPotential_eq_gibbs (κ x) hn'
  refine ⟨⟨W,hw,hi,hl,?_,?_⟩⟩
  · intro y
    apply momentum_block_q_of_section G hG _ _ W hw (A x-Real.log (HeatEquation.prefactor X 1))
    intro o
    change A x+RetainedWarmLikelihood.ell (κ x) g o=_
    rw [ell_eq_gain_relative _ hn'.le]
    dsimp [W]; ring
  · intro z y
    have hh : (1-g^2)⁻¹≤p/η := by
      rw [← inv_div]
      exact (inv_le_inv₀ hn' (div_pos hη hp)).2 hn
    have hR := gainPotential_relative_lower (κ x) hn' (M:=p/η) (by linarith) z y
    convert hR using 1; ring
end
end ColdStartV13.VisitGeneralGainRegression
#print axioms ColdStartV13.VisitGeneralGainRegression.source_section
namespace ColdStartV13.VisitGeneralGainObservation
open Set Real MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitHardActualLowerLaw
open ColdStartV13.VisitGainFamilyObservation
open ColdStartV13.VisitRetainedKernelLaw ColdStartV13.VisitRetainedOUProjection
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitRetainedLikelihoodBridge
open ColdStartV13.VisitHardSignedPosition (lowerLaw)
open ColdStartV13.OUGradientBudget (observedPair)
open scoped ENNReal ProbabilityTheory MeasureTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)

theorem observed (μ : Measure X) [IsProbabilityMeasure μ]
    {g dg : ℝ→ℝ} {a v m p : ℝ} (w : Window g dg a v m) (hp : p∈Icc a (a+1)) (hv1 : g v≤1) :
    ((retainedLaw μ (g v)).prod (stdGaussian X)).map (observedPair (time g v p)) = retainedLaw μ (g p) := by
  have hpv : p≤v := hp.2.trans w.gap.le
  have hvv : v∈Icc a v := ⟨hp.1.trans hpv,le_rfl⟩
  have hp' : p∈Icc a v := ⟨hp.1,hpv⟩
  have hg : g p≤g v := (log_le_log_iff (w.positive _ hp') (w.positive _ hvv)).mp
    ((log_strictMono w).monotoneOn hp' hvv hpv)
  exact (gain_lower_law_observedPair μ (w.positive _ hp') hg hv1).symm

theorem joint_lower (ν : Measure X) [IsProbabilityMeasure ν]
    (κ Hi : Kernel X X) [IsMarkovKernel κ] [IsMarkovKernel Hi] (A J : X→ℝ)
    (hA : Measurable A) (hJ : Measurable J)
    (hν : ν=volume.withDensity (fun x => ENNReal.ofReal (exp (A x-J x))))
    {g dg : ℝ→ℝ} {a v m p η : ℝ} (w : Window g dg a v m) (hp : p∈Icc a (a+1))
    (hη : 0<η) (hn : ∀r∈Icc a v, η/r≤1-(g r)^2) (hHi : ∀x,Hi x=retainedLaw (κ x) (g v))
    (hG : Measurable (Function.uncurry (relativeJointLog κ A (g p)))) :
    retainedLower (ν ⊗ₘ Hi) (time g v p)=lowerLaw J refLog (Function.uncurry (relativeJointLog κ A (g p))) := by
  have hpv : p≤v := hp.2.trans w.gap.le
  have hvv : v∈Icc a v := ⟨hp.1.trans hpv,le_rfl⟩
  have hp' : p∈Icc a v := ⟨hp.1,hpv⟩
  have hpn := (div_pos hη (w.start.trans_le hp.1)).trans_le (hn _ hp')
  have hvn := (div_pos hη (w.start.trans_le hvv.1)).trans_le (hn _ hvv)
  apply lower_reference_law ν Hi κ A J hA hJ hν (time g v p) (g p) (by linarith) hG
  intro x; rw [hHi]
  exact observed (κ x) w hp (by nlinarith [sq_nonneg (g v-1)])
end
end ColdStartV13.VisitGeneralGainObservation
#print axioms ColdStartV13.VisitGeneralGainObservation.observed
#print axioms ColdStartV13.VisitGeneralGainObservation.joint_lower
namespace ColdStartV13.VisitGeneralGainBudget
open Real MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitGeneralGainClock ColdStartV13.VisitRetainedOUTimeBudget
open ColdStartV13.OURetainedMark ColdStartV13.OUGradientBudget ColdStartV13.OUIntegratedMark
open ColdStartV13.VisitSpectralClockBudget ColdStartV13.VisitSpectralEvent
open ColdStartV13.VisitMomentumPair ColdStartV13.VisitMatrixTraceBudget
open ColdStartV13.VisitMatrixEntropyEndpoints ColdStartV13.VisitMatrixCoordinates
open ColdStartV13.VisitRidgeContinuity ColdStartV13.VisitRegularizedKlein
open scoped ENNReal
noncomputable section
variable {gain speed : ℝ→ℝ} {a v m : ℝ}

theorem lower_time (w : Window gain speed a v m) {p : ℝ} (hp : p∈Icc a v) :
    (m/v^2)*(v-p)≤time gain v p := by
  let f := fun p => log (gain p)
  have hm (q : ℝ) (hq : q∈interior (Icc a v)) : HasDerivAt f (speed q) q :=
    (w.derivative q (interior_subset hq)).hasDerivAt (mem_interior_iff_mem_nhds.mp hq)
  exact (convex_Icc a v).mul_sub_le_image_sub_of_le_deriv (f:=f)
    (fun x hx => (w.derivative x hx).continuousWithinAt)
    (fun x hx => (hm x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (speed_floor w (interior_subset hx)).2.trans_eq (hm x hx).deriv.symm)
    p hp v ⟨hp.1.trans hp.2,le_rfl⟩ hp.2

theorem observation_noise (w : Window gain speed a v m) (hv : 1≤v) (hshift : a+2≤v)
    {p : ℝ} (hp : p∈Icc a (a+1)) :
    (m/(1+2*m))/v^2≤1-exp (-(2*time gain v p)) := by
  let t := time gain v p
  have hm := w.rate
  have hv' : 0<v := by linarith
  have ht := lower_time w (show p∈Icc a v from ⟨hp.1,by linarith [hp.2]⟩)
  have hl : m/v^2≤t := (le_mul_of_one_le_right (by positivity : 0≤m/v^2) (by linarith [hp.2] : 1≤v-p)).trans ht
  have h0 : 0≤t := (by positivity : 0≤m/v^2).trans hl
  have hev : 1+2*(m/v^2)≤exp (2*t) := by linarith [Real.add_one_le_exp (2*t)]
  have hden : 0<1+2*(m/v^2) := by positivity
  have hi := (inv_le_inv₀ (exp_pos _) hden).2 hev
  rw [exp_neg]
  change (m/(1+2*m))/v^2≤1-(exp (2*t))⁻¹
  refine le_trans ?_ (sub_le_sub_left hi 1)
  rw [le_sub_iff_add_le]
  field_simp
  nlinarith [sq_nonneg v,mul_nonneg hm.le (by nlinarith : 0≤v^2-1),sq_nonneg m]

section Retained
variable {A E F : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]

theorem mark_budget (w : Window gain speed a v m) (ν : Measure A) [IsProbabilityMeasure ν]
    (κ : Kernel A E) [IsMarkovKernel κ] {f : A×E→F} (hfM : StronglyMeasurable f) (hf : MemLp f 2 (ν ⊗ₘ κ))
    (hMeas : Measurable (Function.uncurry (fibreEnergy κ f))) :
    (∫⁻p in Icc a (a+1),∫⁻x,fibreEnergy κ f (time gain v p) x ∂ν)≤
    ENNReal.ofReal (v^2/m)*ENNReal.ofReal (∫z,‖f z‖^2 ∂ν ⊗ₘ κ) := by
  refine (transfer w (fun t => ∫⁻x,fibreEnergy κ f t x ∂ν)).trans ?_
  apply mul_le_mul_right
  rw [lintegral_lintegral_swap hMeas.aemeasurable]
  exact ou_gradient_budget_retained ν κ hfM hf
end Retained

variable {I : Type*} [Fintype I]
local notation "X" => EuclideanSpace ℝ I
variable [MeasurableSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))] [BorelSpace ((EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I))]
theorem spectral_budget (w : Window gain speed a v m) (μ : Measure X) [IsProbabilityMeasure μ]
    {T : X→(EuclideanSpace ℝ I) →L[ℝ] (EuclideanSpace ℝ I)} (hT : Measurable T) (b : ℝ) {η : ℝ} (hη : 0<η) (hd : 0<dimension I) :
    let f := highMark b T
    let tr := meanTrace μ f
    (∫⁻p in Icc a (a+1),regularizedOUintegrand μ f η (time gain v p))≤
      ENNReal.ofReal (v^2/m)*ENNReal.ofReal (ridgeUpper (dimension I) tr η-ridgeLower (dimension I) tr η) := by
  intro f tr
  exact (transfer w _).trans (mul_le_mul_right (true_matrix_budget_endpoints μ f
    (highMark_stronglyMeasurable b hT) (C:=√(Fintype.card I:ℝ))
    (fun z => thresholdCoordinates_norm b (T z)) (fun z => thresholdCoordinates_psd b (T z)) hη hd) _)
end
end ColdStartV13.VisitGeneralGainBudget
#print axioms ColdStartV13.VisitGeneralGainBudget.observation_noise
#print axioms ColdStartV13.VisitGeneralGainBudget.mark_budget
#print axioms ColdStartV13.VisitGeneralGainBudget.spectral_budget
