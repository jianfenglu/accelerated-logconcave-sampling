import ColdStartV13.V0808GainGridOptionTerminal
import ColdStartV13.V0808GainGridRefreshAnchor
import ColdStartV13.V0808GainGridThinFreshENN

/-! The original uniform fresh fit pays the actual zero-coefficient
anchor; the signed material price closes both the Ω integral and the
finite-precision terminal estimate, on that same fitted chart. -/
namespace ColdStartV13.V0808GainGridOptionPrice
open Set MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitLocalActualRayEnvelope (boxNode)
open ColdStartV13.VisitCoefficientOmegaResidual ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.V0808GainGridWideMark (energy pairTimes pairG₁ pairG₂)
open ColdStartV13.V0808GainGridRefreshAnchor (zeroSource zeroTime native_gains)
open ColdStartV13.V0808GainGridOptionTerminal (terminalCap)
open ColdStartV13.V0808GainGridOptionOmega (poly)
open ColdStartV13.VisitStackPaidRiesz ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

/-- Same native log RN derivative and inverse lift; the original
fresh donor does not rely on a new likelihood or independent choice
of chart. Only its already absent raw W/G covector is set to zero. -/
theorem source_eq (μ : Measure X) (r g₁ g₂ : ℝ) (θ : X→B≃ᵐB) (a : X×B) :
    zeroSource μ r g₁ g₂ θ a=VisitStackAuxiliaryFreshConsumer.sourceScore μ r g₁ g₂ θ a := by
  let Q := VisitStackAuxiliaryFreshConsumer.sourceScore μ r g₁ g₂ θ a
  let L := V0808GainGridNativePiola.Piola.liftMap (fun z : X×B=>θ z.1 z.2) a
  let S := ContinuousLinearMap.snd ℝ X B
  change Q+(0:B→L[ℝ]ℝ).comp (S.comp L-S)=Q
  simp only [ContinuousLinearMap.zero_comp,add_zero]

/-- Original same-bank price for each signed grid node. The right hand
constants retain the exact stock polynomial and finite-precision cap. -/
theorem actual (target : ℕ) :
    ∃ Amin : ℕ, ∀ {d : ℕ} (C : Data d), Amin≤C.A→
    ∀ (step : ℕ) (t : ℝ),t∈Icc (0:ℝ) (1/2)→
    ∀ (_cl : C.ClockChoice) (Λ : Measure (Space d×Space d)) [IsProbabilityMeasure Λ]
      (ν : Measure (Space d)) [IsProbabilityMeasure ν],klDiv Λ (ν.prod (stdGaussian (Space d)))≠⊤→
    ∀ (Ipos : ℝ≥0∞) (ζ : Reduction C.p C.H) (i : Root C.p) (a : Prefix C.p C.H)
      (node : Option (Cube C.p)) (u : Icc (0:ℝ) 1),
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let K := ENNReal.ofReal (((2:ℝ)^C.L)⁻¹^target)
    ∀(θ : Space d→(Space d×Space d)≃ᵐ(Space d×Space d))
      (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 (pairTimes (zeroTime u) node) α b),
    let E := energy C i a Λ ζ node (zeroTime u) θ
    (avg C step Λ (E 1)≤2*K+(4*ENNReal.ofReal (poly C*C.a))*bill C step Λ ν Ipos) ∧
    ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→p≤endPoint C.L+6→
      (∫⁻ x,E 1 s x p ∂Λ.fst)≤2*K+
        (4*terminalCap C)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian (Space d)))).toReal-
          (klDiv Λ.fst ν).toReal) := by
  obtain ⟨Amin,hFresh⟩ := V0808GainGridThinFreshENN.actual target
  refine ⟨Amin,?_⟩
  intro d C hA step t ht cl Λ _ ν _ hKL Ipos ζ i a node u l hr K θ hθ E
  let k : Option (Cube C.p) := node
  let r := radius C.q i.val l
  let μ := gibbs (scaledPotential C.U C.a)
  have hAnchor (α : Space d) : (∫⁻ z : Space d×Space d,
      ENNReal.ofReal (∑ b : Option Bool,‖pairPaid r
        (zeroSource μ r (pairG₁ C.q k) (pairG₂ C.q C.L k) θ (α,z)) b‖^2)
        ∂((stdGaussian (Space d)).prod (stdGaussian (Space d))))≤K := by
    have HH := hFresh C hA i a (pairTimes (zeroTime u) k) θ hθ α
    rw [←(native_gains C k u).1,←(native_gains C k u).2] at HH
    simp_rw [source_eq]
    exact HH
  have hZ (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (x : Space d) (p : ℝ) (hp : 10≤p) :
      E 0 s x p≤K :=
    V0808GainGridRefreshAnchor.zero_le C Λ x i a ζ s p hs hp k u K θ hθ hAnchor
  refine ⟨V0808GainGridOptionOmega.with_fresh C step ht cl Λ ν hKL Ipos ζ i a node (zeroTime u) K θ hθ hZ,?_⟩
  intro s hs p hp hmax
  exact V0808GainGridOptionTerminal.with_fresh C ht cl Λ ν hKL i a ζ hs hp hmax node (zeroTime u) K θ hθ
    (fun x=>hZ s hs x p hp)

end
end ColdStartV13.V0808GainGridOptionPrice
