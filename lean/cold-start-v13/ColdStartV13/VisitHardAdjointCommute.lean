import ColdStartV13.VisitRectangularPositionAdjoint
import ColdStartV13.VisitPositionClockMarker
import ColdStartV13.VisitClockPositionEnvelope

namespace ColdStartV13.VisitHardAdjointCommute
set_option maxSynthPendingDepth 24
set_option synthInstance.maxSize 4096
open MeasureTheory ProbabilityTheory Real Finset InnerProductSpace ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitRectangularPositionAdjoint (sourceR sourceR_fderiv)
open ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMatrixPositionCutoff (localDiv)
open scoped RealInnerProductSpace Gradient ENNReal
noncomputable section
variable {I K : Type*} [Fintype I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Op" => (X→L[ℝ]X)
local notation "DOp" => (X→L[ℝ]Op)
local notation "Γ" => stdGaussian X

/-- The native rectangular unweighted position divergence is a bounded
linear function of the literal Q and DₓQ jet at fixed upper x. -/
def jetPayoff (J : X→ℝ) (N : X→Y→L[ℝ]X) (x : X) : (Op×DOp)→L[ℝ]Y :=
  ∑ i : I,
    let e := std i
    let B := (ContinuousLinearMap.apply ℝ X e).comp (fst ℝ Op DOp)
    let dB := (ContinuousLinearMap.apply ℝ X e).comp
      ((ContinuousLinearMap.apply ℝ Op e).comp (snd ℝ Op DOp))
    ⟪gradient J x,e⟫_ℝ • (N x).adjoint.comp B -
      ((N x).adjoint.comp dB+(fderiv ℝ N x e).adjoint.comp B)

theorem localDiv_jetPayoff (J : X→ℝ) (N : X→Y→L[ℝ]X) (T : X→Op) (x : X)
    (hN : DifferentiableAt ℝ N x) (hT : DifferentiableAt ℝ T x) :
    localDiv (std (I:=I)) (gradient J) (sourceR N T) x =
      jetPayoff J N x (T x,fderiv ℝ T x) := by
  unfold localDiv jetPayoff
  rw [_root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [sourceR_fderiv N T x _ hN hT]
  rfl

/-- Commute the actual precision-window/OU average through the native
reference adjoint. This is an equality for the unnormalized sign selector,
not just a semigroup differentiation statement for constant N. -/
theorem selected_adjoint_eq_average (J : X→ℝ) (N : X→Y→L[ℝ]X) (hN : Differentiable ℝ N)
    (w : ℝ→S→X) (c a v : ℝ) (χ : ℝ→ℝ) (x o : X)
    (hχ : ∀ p, χ p ≤ 1)
    (hw : ∀ᵐ p ∂bumpLaw a χ, ContDiff ℝ 2 (w p))
    (he : positionEnvelope ((bumpLaw a χ).prod Γ) (retainedBlock w c v o) x) :
    let ρ := (bumpLaw a χ).prod Γ
    let T := selectedBlock w c a v χ o
    let δ := fun q : ℝ×X => localDiv (std (I:=I)) (gradient J)
      (sourceR N (fun y => retainedBlock w c v o y q)) x
    Integrable δ ρ ∧ localDiv (std (I:=I)) (gradient J) (sourceR N T) x = ∫ q, δ q ∂ρ := by
  intro ρ T δ
  let _ : IsFiniteMeasure (bumpLaw a χ) := (bumpLaw_subprobability a χ hχ).1
  let B := retainedBlock w c v o x
  let D := fun q => fderiv ℝ (fun y => retainedBlock w c v o y q) x
  let Z := fun q => (B q,D q)
  obtain ⟨hB,hD,hT⟩ := selectedBlock_hasFDerivAt w c a v χ x o hw he
  have hI : Integrable Z ρ := (show Integrable B ρ from hB).prodMk (show Integrable D ρ from hD)
  have hval : (∫ q, Z q ∂ρ) = (T x,fderiv ℝ T x) := by
    rw [show fderiv ℝ T x = _ from hT.fderiv]
    exact integral_pair hB hD
  have hP : δ =ᵐ[ρ] fun q => jetPayoff J N x (Z q) := by
    have hh : ∀ᵐ q : ℝ×X ∂ρ, ContDiff ℝ 2 (w q.1) :=
      (measurePreserving_fst (μ:=bumpLaw a χ) (ν:=Γ)).quasiMeasurePreserving.ae hw
    filter_upwards [hh] with q hq
    exact localDiv_jetPayoff J N _ x (hN x) (retainedBlock_differentiable w c v o q hq x)
  refine ⟨((jetPayoff J N x).integrable_comp hI).congr hP.symm,?_⟩
  rw [localDiv_jetPayoff J N T x (hN x) hT.differentiableAt,←hval,←(jetPayoff J N x).integral_comp_comm hI]
  exact integral_congr_ae hP.symm

/-- The native unweighted adjoint commutation takes only the source
lower jets on the selected interval; no envelope must be postulated. -/
theorem physical_window_adjoint_eq_average (J : X→ℝ) (N : X→Y→L[ℝ]X) (hN : Differentiable ℝ N)
    (w : ℝ→S→X) {c a v : ℝ} (hc : 0≤c) (hc' : c≤1/128) (ha : 10≤a) (hv : v∈Set.Icc (a+2) (a+3))
    (χ : ℝ→ℝ) (hχ : ∀ p, χ p ≤ 1) (x o : X)
    (hW : ∀ p∈Set.Icc a (a+1), ContDiff ℝ 2 (w p))
    (hD1 : Measurable (fun q : ℝ×S => fderiv ℝ (w q.1) q.2))
    (hD2 : Measurable (fun q : ℝ×S => fderiv ℝ (fderiv ℝ (w q.1)) q.2))
    {s : Set X} (hs : s ∈ nhds x) {C : ℝ} (hC : 0≤C) (n : ℕ)
    (hGrow : ∀ x'∈s, ∀ p∈Set.Icc a (a+1), ∀ z : X,
      ‖fderiv ℝ (w p) (x',z)‖≤C*(1+‖z‖)^n ∧
      ‖fderiv ℝ (fderiv ℝ (w p)) (x',z)‖≤C*(1+‖z‖)^n) :
    let ρ := (bumpLaw a χ).prod Γ
    let T := selectedBlock w c a v χ o
    let δ := fun q : ℝ×X => localDiv (std (I:=I)) (gradient J)
      (sourceR N (fun y => retainedBlock w c v o y q)) x
    Integrable δ ρ ∧ localDiv (std (I:=I)) (gradient J) (sourceR N T) x = ∫ q, δ q ∂ρ := by
  exact selected_adjoint_eq_average J N hN w c a v χ x o hχ
    ((bumpLaw_supported a χ).mono hW)
    (VisitClockPositionEnvelope.clock_position_envelope_of_polynomial w hc hc' ha hv χ hχ
      hW hD1 hD2 x o hs hC n hGrow)

end
end ColdStartV13.VisitHardAdjointCommute
#print axioms ColdStartV13.VisitHardAdjointCommute.selected_adjoint_eq_average
#print axioms ColdStartV13.VisitHardAdjointCommute.physical_window_adjoint_eq_average
