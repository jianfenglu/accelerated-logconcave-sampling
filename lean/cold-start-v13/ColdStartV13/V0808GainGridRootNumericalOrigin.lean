import ColdStartV13.VisitCoefficientInitialDyadicFresh
import ColdStartV13.VisitCoefficientZeroOriginAbsorption
import ColdStartV13.V0808GainGridOptionOmega
import ColdStartV13.VisitGaussianInitialSignedDonor
import ColdStartV13.VisitGaussianInitialUnderAngularMoment
/-! The original root-only numerical fit, without the unrelated local
and mixed bracket branches of VisitCoefficientZeroCollapse. -/
open private avg_cap from ColdStartV13.V0808GainGridOptionOmega

namespace ColdStartV13.V0808GainGridRootNumericalOrigin.Fit
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.GibbsCurvature
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ForceMixing ColdStartV13.VisitCoefficientInitialOmega
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientInitialDyadicFresh
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitLengthDensity
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitShift
open ColdStartV13.ScheduledComparisonLaw
open InformationTheory
open scoped ENNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

/-- Exactly the numerical conclusion of the named initial Fejér theorem, with
its fixed-center half clock and its *one* shared scalar witness for both rows.
The separate analytic input to that theorem is the original signed terminal
moment, not a hypothesis comparing either native score/velocity field. -/
def Native (C:Data d) (J:ℕ) :Prop:=
  let f:=meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
  ∀x:E,∃A:ℝ→E→E,(∀z,A 0 z=z) ∧ (∀v∈Icc (0:ℝ) 1,∀z,
    HasDerivAt (fun s=>A s z) ((-1/2:ℝ) • VisitInitialLieForce.raw f x (v,A v z)) v) ∧
    ∀v∈Icc (0:ℝ) 1,∀b:Bool,
      let S:=fun (t:ℝ) z=>A (2*t) z
      let err:=fun z=>VisitGaussianInitialMismatch.readout C.frame (v/2) x b z-
        (if b then deriv (fun t=>S t z) (v/2) else S (v/2) z)
      MemLp err 2 (stdGaussian E) ∧
      (∫z,‖err z‖^2 ∂stdGaussian E)≤(base C)⁻¹^J

private theorem initial_score_physical (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] (ν : Measure E) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian E))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (K : ℝ≥0∞)
    (h : ∀ x : E,∀ p,10≤p→scoreEnergy C t Λ ζ 0 x p≤K) :
    avg C step Λ (scoreEnergy C t Λ ζ)≤2*K+
      ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  apply (VisitCoefficientInitialOmega.score C step ht u Λ ν hKL Ipos ζ).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_right (avg_cap C step Λ _ K (fun _ _ x p hp=>h x p hp)) 2

private theorem initial_delta_physical (C : Data d) (step : ℕ) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (E×E)) [IsProbabilityMeasure Λ] (ν : Measure E) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian E))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (K : ℝ≥0∞)
    (h : ∀ x : E,∀ p,10≤p→deltaEnergy C t Λ ζ 0 x p≤K) :
    avg C step Λ (deltaEnergy C t Λ ζ)≤2*K+
      ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*(ENNReal.ofReal hi*bill C step Λ ν Ipos) := by
  apply (VisitCoefficientInitialOmega.delta C step ht u Λ ν hKL Ipos ζ).trans
  apply add_le_add _ le_rfl
  exact mul_le_mul_right (avg_cap C step Λ _ K (fun _ _ x p hp=>h x p hp)) 2

theorem actual_frame (C:Data d) (hA:90≤C.A):
    posteriorFrame hA C.k16 rfl C.cut C.hk C.hsc C.hU C.hlip C.x₀ C.hmode=C.frame:=rfl

theorem actual_epsilon (C:Data d):Precision.ε₀ C.A C.k=(base C)⁻¹:=
  Precision.ε₀_dyadic C.k16 rfl

theorem fixed_tape (C:Data d) {J:ℕ} (H:Native C J) :
    ∃S:Z→ℝ→E,InitialGenuine C S ∧
      ∀ t∈Icc (0:ℝ) (1/2),∀x:E,
        (∫z,‖VisitInitialOutputMarkedEnergy.B C.frame t x z-S (x,z) t‖^2 ∂stdGaussian E)≤(base C)⁻¹^J ∧
        (∫z,‖deriv (fun v=>VisitInitialOutputMarkedEnergy.B C.frame v x z) t-
          deriv (S (x,z)) t‖^2 ∂stdGaussian E)≤(base C)⁻¹^J:=by
  classical
  dsimp only [Native] at H
  choose A hA using H
  let S:=fun (p:Z) t=>A p.1 (2*t) p.2
  refine ⟨S,from_half_clock C A (fun x=>(hA x).1) (fun x=>(hA x).2.1),?_⟩
  intro t ht x
  have hv:2*t∈Icc (0:ℝ) 1:=⟨by linarith only [ht.1],by linarith only [ht.2]⟩
  have he:2*t/2=t:=by ring
  have h₀:=((hA x).2.2 (2*t) hv false).2
  have h₁:=((hA x).2.2 (2*t) hv true).2
  constructor
  · simpa [VisitGaussianInitialMismatch.readout,S,he] using h₀
  · simpa [VisitGaussianInitialMismatch.readout,S,he] using h₁

theorem zero_origin : ∃J:ℕ,∀{d:ℕ} (C:Data d) (_H:Native C J)
    (_i:Root C.p) (_a:Prefix C.p C.H) {t:ℝ} (_ht:t∈Icc (0:ℝ) (1/2))
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ζ:Reduction C.p C.H),
    ∀x p,10≤p→
      scoreEnergy C t Λ ζ 0 x p≤ENNReal.ofReal ((base C)⁻¹^4) ∧
      deltaEnergy C t Λ ζ 0 x p≤ENNReal.ofReal ((base C)⁻¹^4):=by
  obtain ⟨J,hJ⟩:=VisitCoefficientInitialDyadicFresh.all 4
  refine ⟨J,?_⟩
  intro d C H i a t ht Λ _ ζ x p hp
  obtain ⟨S,hS,hfit⟩:=fixed_tape C H
  exact hJ C i a t ht S hS (fun y=>(hfit t ht y).1) (fun y=>(hfit t ht y).2) Λ ζ x hp

/-- The actual initial coefficient increase and averaged score/velocity marks,
with exactly the manuscript anchor and no extra source law or moment. -/
theorem manuscript : ∃J:ℕ,∀{d:ℕ} (C:Data d) (_H:Native C J)
    (_i:Root C.p) (_a:Prefix C.p C.H) (step:ℕ) {t:ℝ} (_ht:t∈Icc (0:ℝ) (1/2))
    (_u:C.ClockChoice) (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    (Ipos:ℝ≥0∞) (ζ:Reduction C.p C.H) (M I ξ K:ℝ≥0∞),
    let T:=M+I+ξ*K+ENNReal.ofReal ((base C)⁻¹^2)
    let Δ:=ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*
      (ENNReal.ofReal hi*bill C step Λ ν Ipos)
    avg C step Λ (scoreEnergy C t Λ ζ)≤ENNReal.ofReal C.a*T+Δ ∧
      avg C step Λ (deltaEnergy C t Λ ζ)≤ENNReal.ofReal C.a*T+Δ:=by
  obtain ⟨J,hJ⟩:=zero_origin
  refine ⟨J,?_⟩
  intro d C H i a step t ht u Λ _ ν _ hKL Ipos ζ M I ξ K T Δ
  let K₀:=ENNReal.ofReal ((base C)⁻¹^4)
  have h (x:V (Fin d)) (p:ℝ) (hp:10≤p):scoreEnergy C t Λ ζ 0 x p≤K₀ ∧
      deltaEnergy C t Λ ζ 0 x p≤K₀:=hJ C H i a ht Λ ζ x p hp
  have H₀:2*K₀≤ENNReal.ofReal C.a*T:=VisitCoefficientZeroOriginAbsorption.manuscript C M I ξ K
  exact ⟨(initial_score_physical C step ht u Λ ν hKL Ipos ζ K₀
      (fun x p hp=>(h x p hp).1)).trans (add_le_add H₀ le_rfl),
    (initial_delta_physical C step ht u Λ ν hKL Ipos ζ K₀
      (fun x p hp=>(h x p hp).2)).trans (add_le_add H₀ le_rfl)⟩
end
end ColdStartV13.V0808GainGridRootNumericalOrigin.Fit
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.Fit.fixed_tape
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.Fit.zero_origin
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.Fit.manuscript
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.Fit.actual_frame
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.Fit.actual_epsilon

namespace ColdStartV13.V0808GainGridRootNumericalOrigin
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.V0808GainGridRootNumericalOrigin.Fit
open ColdStartV13.VisitCoefficientInitialOmega ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitLengthDensity
open InformationTheory
open scoped ENNReal
noncomputable section
variable {d:ℕ}

/-- Both actual initial Fejér reads, paired with one genuine scalar flow
and using the actual named angular moment, not a new comparison input. -/
theorem native (C:Data d) (i:Root C.p) (a:Prefix C.p C.H) (J:ℕ)
    (hHuge:6602≤C.A) (hPow:2*(J+3)+1≤C.A):Native C J:=by
  unfold Native
  dsimp only
  intro x
  have h90:90≤C.A:=by omega
  have hDim:(d:ℝ)≤(2:ℝ)^C.L:=(list_budget C i a).2.1
  obtain ⟨_Y,_Q,_hY,S,h₀,hS,hFit⟩:=
    VisitGaussianInitialFromMoment.actual (d:=d) (A₀:=C.A) (K:=C.k) (s:=C.s) (B:=J)
      hHuge hPow C.k16 rfl C.cut hDim
      C.hk C.hU C.hsc C.hlip C.x₀ C.hmode x
  refine ⟨S,h₀,hS,?_⟩
  intro v hv b
  have hv' : v∈QuadratureTensor.unit := hv
  rw [actual_frame C h90,actual_epsilon C] at hFit
  have h := hFit v hv' b
  constructor
  · exact h.1
  · exact h.2

/-- With the original large absolute schedule, the genuine initial
one-coefficient increase has the manuscript aT anchor and the exact
remaining physical table bill. -/
theorem manuscript : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (_i:Root C.p) (_a:Prefix C.p C.H) (step:ℕ) {t:ℝ} (_ht:t∈Icc (0:ℝ) (1/2))
    (_u:C.ClockChoice) (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    (Ipos:ℝ≥0∞) (ζ:Reduction C.p C.H) (M I ξ K:ℝ≥0∞),
    let T:=M+I+ξ*K+ENNReal.ofReal ((base C)⁻¹^2)
    let Δ:=ENNReal.ofReal (VisitCoefficientInitialPricePolynomial.poly C*C.a)*
      (ENNReal.ofReal hi*bill C step Λ ν Ipos)
    avg C step Λ (scoreEnergy C t Λ ζ)≤ENNReal.ofReal C.a*T+Δ ∧
      avg C step Λ (deltaEnergy C t Λ ζ)≤ENNReal.ofReal C.a*T+Δ:=by
  obtain ⟨J,hJ⟩:=Fit.manuscript
  refine ⟨max 6602 (2*(J+3)+1),?_⟩
  intro d C hA i a step t ht u Λ _ ν _ hKL Ipos ζ M I ξ K
  have hn:=native C i a J ((le_max_left _ _).trans hA) ((le_max_right _ _).trans hA)
  exact hJ C hn i a step ht u Λ ν hKL Ipos ζ M I ξ K
end
end ColdStartV13.V0808GainGridRootNumericalOrigin
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.native
#print axioms ColdStartV13.V0808GainGridRootNumericalOrigin.manuscript
