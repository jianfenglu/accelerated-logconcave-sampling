import ColdStartV13.VisitCoefficientNativeZeroGaussian
import ColdStartV13.VisitCoefficientTreeOriginArithmetic
import ColdStartV13.VisitCoefficientZeroCollapse
import ColdStartV13.VisitCoefficientZeroOriginAbsorption
namespace ColdStartV13.VisitCoefficientActualLocalOrigin
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientOmegaResidual
open ColdStartV13.VisitCoefficientOmegaPrice ColdStartV13.VisitLengthDensity
open InformationTheory
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientLocalBarePoint
open scoped ENNReal
noncomputable section

/-- All three native same-tape Gaussian origins on the actual scalar
and clock orbits. The angular RMS witness is the named actual result. -/
theorem fibre (target:ℕ): ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool) (f:Field) (x:V (Fin d)),
    (∫⁻ w,∫⁻ g,ENNReal.ofReal (∑j,(gaussianE C u i a term f x w g j)^2)
      ∂stdGaussian (V (Fin d)) ∂stdGaussian (V (Fin d)))≤ENNReal.ofReal ((base C)⁻¹^target):=by
  obtain ⟨Amin,HA⟩:=VisitCoefficientNativeZeroGaussian.actual target
  refine ⟨Amin,?_⟩
  intro d C hA u i a term f x
  have h:=HA C hA u i a term x
  cases f
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Same original finite-p, r and length law for every address. One
additional dyadic power is kept for the true q⁻¹ tree cardinal charge;
no independently conditioned Gaussian residual is substituted. -/
theorem tree_origin : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (step:ℕ) {t:ℝ} (_ht:t∈Icc (0:ℝ) (1/2))
    (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool) (f:Field)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ] (ζ:Reduction C.p C.H),
    avg C step Λ (VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 0)≤ENNReal.ofReal ((base C)⁻¹^5):=by
  obtain ⟨Amin,HA⟩:=fibre 5
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u i a term f Λ _ ζ
  let K:=ENNReal.ofReal ((base C)⁻¹^5)
  apply VisitCoefficientZeroCollapse.avg_cap C step Λ _ K
  intro s hs x p hp
  exact VisitCoefficientZeroCollapse.local_input_cap C ht u Λ x i a term f ζ hs hp K
    (fun w=>HA C hA u i a term f w)
/-- The native local coefficient-one energies, with the actual manuscript
anchor and unchanged bracket law/table cost. -/
theorem manuscript : ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A)
    (step:ℕ) {t:ℝ} (_ht:t∈Icc (0:ℝ) (1/2))
    (u:C.ClockChoice) (i:Root C.p) (a:Prefix C.p C.H) (term:Bool) (f:Field)
    (Λ:Measure (V (Fin d)×V (Fin d))) [IsProbabilityMeasure Λ]
    (ν:Measure (V (Fin d))) [IsProbabilityMeasure ν]
    (_hKL:klDiv Λ (ν.prod (stdGaussian (V (Fin d))))≠⊤)
    (Ipos:ℝ≥0∞) (ζ:Reduction C.p C.H) (M I ξ K:ℝ≥0∞),
    avg C step Λ (VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 1)≤
      ENNReal.ofReal C.a*(M+I+ξ*K+ENNReal.ofReal ((base C)⁻¹^2))+
        (4*ENNReal.ofReal (VisitCoefficientLocalPolynomial.poly C*C.a))*bill C step Λ ν Ipos:=by
  obtain ⟨Amin,HA⟩:=fibre 4
  refine ⟨Amin,?_⟩
  intro d C hA step t ht u i a term f Λ _ ν _ hKL Ipos ζ M I ξ K
  let K₀:=ENNReal.ofReal ((base C)⁻¹^4)
  exact (VisitCoefficientZeroCollapse.local_physical C step ht u Λ ν hKL Ipos ζ i a term f K₀
    (fun x=>HA C hA u i a term f x)).trans
      (add_le_add (VisitCoefficientZeroOriginAbsorption.manuscript C M I ξ K) le_rfl)
end
end ColdStartV13.VisitCoefficientActualLocalOrigin
#print axioms ColdStartV13.VisitCoefficientActualLocalOrigin.fibre
#print axioms ColdStartV13.VisitCoefficientActualLocalOrigin.tree_origin
#print axioms ColdStartV13.VisitCoefficientActualLocalOrigin.manuscript
