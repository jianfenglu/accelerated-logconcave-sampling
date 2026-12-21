import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808InitialHeldScoreRows

/-! Typed fold of the pointwise native score onto the literal original
x-outer compact-tape integral. No change of integration order. -/
namespace ColdStartV13.V0808InitialHeldScoreIdentity
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.V0808InitialHEBRootProduct (pricedRead zeroLocal)
open ColdStartV13.V0808DirectPhysicalSquarePrice (scoreEnergy)
open ColdStartV13.V0808InitialHeldScoreRows (Tape tapeLaw read rawSquare)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)

private theorem energy_tape (C : Data d) (t s p : ℝ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (x : X) :
    let μ := Λ.condKernel x
    let ζ := zeroLocal C.p C.H
    scoreEnergy C t Λ ζ s x p =
      ∫⁻ y : Tape C,rawSquare C t μ x ζ s p y ∂tapeLaw C μ ζ s p := rfl

private theorem priced_tape (C : Data d) (s p : ℝ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (test : Q→ℝ≥0∞) :
    let ζ := zeroLocal C.p C.H
    pricedRead (grid:=C.p) C.H Λ s p test =
      ∫⁻ x : X,∫⁻ y : Tape C,test (read C (Λ.condKernel x) x ζ s p y)
        ∂tapeLaw C (Λ.condKernel x) ζ s p ∂Λ.fst := rfl

theorem fixed (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (s : ℝ) {p : ℝ} (hp : 10≤p) :
    (∫⁻ x,scoreEnergy C t Λ (zeroLocal C.p C.H) s x p ∂Λ.fst)=
      pricedRead (grid:=C.p) C.H Λ s p (square C t s) := by
  let ζ := zeroLocal C.p C.H
  let f := fun x : X=>scoreEnergy C t Λ ζ s x p
  let g := fun x : X=>∫⁻ y : Tape C,square C t s (read C (Λ.condKernel x) x ζ s p y)
    ∂tapeLaw C (Λ.condKernel x) ζ s p
  have hx (x : X) : f x=g x := by
    let μ := Λ.condKernel x
    have hy : (∫⁻ y : Tape C,rawSquare C t μ x ζ s p y ∂tapeLaw C μ ζ s p)=g x :=
      lintegral_congr (μ:=tapeLaw C μ ζ s p)
        (V0808InitialHeldScoreRows.point C ht μ x ζ s hp)
    exact (energy_tape C t s p Λ x).trans hy
  exact (lintegral_congr (μ:=Λ.fst) (f:=f) (g:=g) hx).trans (priced_tape C s p Λ (square C t s)).symm
end
end ColdStartV13.V0808InitialHeldScoreIdentity
#assert_standard_axioms ColdStartV13.V0808InitialHeldScoreIdentity.fixed
#print axioms ColdStartV13.V0808InitialHeldScoreIdentity.fixed
