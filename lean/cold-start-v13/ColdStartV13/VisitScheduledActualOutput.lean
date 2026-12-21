import ColdStartV13.VisitScheduledActualOutputCore
import ColdStartV13.VisitDriverReadout
import ColdStartV13.VisitDriverSeed
import ColdStartV13.VisitSelectedFinalTV
import ColdStartV13.VisitIdealDriverStep
import ColdStartV13.KineticTerminalMarginals

/-! The true original-coordinate executable output, on its actual
addressed Gaussian input. The comparison law is precisely the
retained-history marginal from the kinetic proof. -/
namespace ColdStartV13.VisitScheduledActualOutput
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Real WithLp
open ColdStartV13.VisitDriverTape ColdStartV13.VisitDriverReadout ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitDriverSeed
open ColdStartV13.VisitScheduledDriver ColdStartV13.VisitModerateRunBudget
open ColdStartV13.VisitSelectedFinalTV ColdStartV13.VisitIdealDriverStep
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.KineticTerminalMarginals
open ColdStartV13.PhysicalLengthReplay ColdStartV13.KineticTerminalAffine
open ColdStartV13.V13OriginalNormalization ColdStartV13.Precision
open ColdStartV13.GibbsCurvature ColdStartV13.ModerateDecoderTransfer ColdStartV13.TVTransfer
open scoped ENNReal NNReal ProbabilityTheory MeasureTheory
noncomputable section

variable {d : ℕ} [Nontrivial (Space d)]

theorem scale_div_sqrt {L a : ℝ} (hL : 0<L) (ha : 0<a) :
    scale (L/a)=√(a/L) := by
  rw [scale_div_eq hL ha,Real.sqrt_div ha.le]
  unfold scale
  rw [div_eq_mul_inv,mul_comm]

/-- Original-coordinate executable law satisfies the requested TV
once the local paired transition and leaf certificates are discharged
and the ideal energy gives its two budgets. No arbitrary end law or
extra terminal TV hypothesis is used. -/
theorem actual_moderate_tv_of_certificates {U : Space d→ℝ} (hU : Differentiable ℝ U)
    (xstar : Space d) {m₀ : ℝ} (hm₀ : 0<m₀) {L₀ : ℝ≥0}
    (hSC : StrongConvexOn univ m₀ U) (hLip : LipschitzWith L₀ (gradient U))
    (hMode : ∀ x, U xstar≤U x)
    {A cut : ℕ} {ε : ℝ} (hAB : 16*(cut+10)≤A) (hε : 0<ε)
    (hd : 1≤d) (hbranch : (L₀:ℝ)/m₀≤size d ε^cut) :
    let κ := (L₀:ℝ)/m₀
    let s := depthExponent A (size d ε)
    let K := 2^s
    let p := s*A
    let k := K/2-1
    let e := ε₀ A K
    let N := steps A K s κ
    let θ := ξ A K κ
    let R := √((d:ℝ)*bits A K s/m A K κ)
    let W := scaledPotential (normalized U xstar L₀) (a A K)
    let g := fun x => (normalizedOracleRun xstar.ofLp (√(a A K/L₀))
      (originalGradientCoords U) x).value
    let T := implementedStep (p:=p) (q A K) (bits A K s) θ k g
    let D := decoderMap (p:=p) (q A K) (bits A K s) e k g
    ∀ F : Frame p (q A K) (bits A K s) (Space d),
    let ν := idealMixedPhase F k θ
    (∀ j, Measurable (T j)) →
    Measurable D →
    (∀ j<N, ∀ᵐ w ∂ν j,
      eventTV (blockKernel (T j) w) (idealStep F k θ w)≤e^2*(1+‖w.1‖+‖w.2‖)) →
    (∀ j<N, Integrable (fun w : Phase d => ‖w.1‖^2+‖w.2‖^2) (ν j) ∧
      (∫ w, ‖w.1‖^2+‖w.2‖^2 ∂ν j)≤324*R^2) →
    (∀ hP : IsProbabilityMeasure (gibbs W), letI : IsProbabilityMeasure (gibbs W) := hP
      ∀ᵐ w ∂stationary (gibbs W),
      eventTV (blockKernel D w) (idealDecoder (gibbs W) w)≤4*e*(√(d:ℝ)+‖w.1‖)) →
    klDiv (ν N) (stationary (gibbs W))≤ENNReal.ofReal (2*e) →
    eventTV (actualOutput U xstar L₀ A ε κ) (gibbs U)≤ε := by
  intro κ s K p k e N θ R W g T D F ν hT hD hPhysical hMom hDecode hKL
  let ρ := rawStateLaw seed T
  let I := fun j => blockKernel (T j)
  let Kt := fun (_ : ℕ) => idealStep F k θ
  let decoder := blockKernel D
  let : ∀ j, IsProbabilityMeasure (ρ j) := rawStateLaw_probability (seed_measurable d) hT
  let : ∀ j, IsProbabilityMeasure (ν j) := fun j => inferInstanceAs (IsProbabilityMeasure (idealMixedPhase F k θ j))
  let : ∀ j, IsMarkovKernel (I j) := fun j => blockKernel_markov (hT j)
  let : ∀ j, IsMarkovKernel (Kt j) := fun _ => idealStep_markov F k θ
  let : IsMarkovKernel decoder := blockKernel_markov hD
  have hInit : ρ 0=ν 0 := by
    rw [show ρ 0=(baseMeasure d).map seed from rawStateLaw_zero (seed_measurable d) T,actual_seed_law]
    unfold ν
    rw [idealMixedPhase_eq_history_mix,idealMixedPhase_zero]
  have hNrec (j : ℕ) : ν (j+1)=Kt j ∘ₘ ν j := by
    unfold ν Kt
    rw [idealMixedPhase_eq_history_mix,idealMixedPhase_eq_history_mix]
    exact idealMixedPhase_succ F k θ j
  have hDim : Module.finrank ℝ (Space d)=d := finrank_euclideanSpace_fin
  have hBranch' : (L₀:ℝ)/m₀≤size (Module.finrank ℝ (Space d)) ε^cut := by rwa [hDim]
  have hD' : 1≤Module.finrank ℝ (Space d) := by rwa [hDim]
  have hTV := selected_actual_final_tv hU xstar hm₀ hSC hLip hMode hAB hε hD' hBranch'
    ρ ν I Kt decoder hInit
  simp only [hDim] at hTV
  have hSel := hTV (fun j _ => rawStateLaw_succ (seed_measurable d) hT j) (fun j _ => hNrec j)
    hPhysical hMom hDecode hKL
  have hp : 1≤p := by
    have hCut : A^2≤K := (selected_fit A (size d ε)).1
    have hK : 16≤K := (show 16≤A^2 by nlinarith).trans hCut
    have hs : 4≤s := exponent_ge_four hK (show K=2^s from rfl)
    exact Nat.mul_pos (by omega) (by omega)
  have hL₀' : 0<(L₀:ℝ) := hm₀.trans_le (original_condition_ge_one hSC hU hLip)
  have ha : 0<a A K := a_pos (show 1≤K from Nat.one_le_pow s 2 (by decide))
  have hf : (fun z : Space d => toLp 2 xstar.ofLp+√(a A K/L₀) • z)=
      moderateAffine xstar L₀ (a A K) := by
    funext z
    unfold moderateAffine affine
    rw [scale_div_sqrt hL₀' ha]
  rw [actualOutput,actual_driver_law A ε κ L₀ xstar.ofLp (originalGradientCoords U) hp hT hD,hf]
  exact hSel

end
end ColdStartV13.VisitScheduledActualOutput

#print axioms ColdStartV13.VisitScheduledActualOutput.actual_moderate_tv_of_certificates
