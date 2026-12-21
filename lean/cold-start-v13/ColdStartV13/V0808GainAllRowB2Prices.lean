import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalB2Prices
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainStarNativeB2

/-! The second spatial derivative charge in the upper mixed gain window,
on every original physical address, with no externally supplied chart
certificate. This includes the initial root at time zero. -/
namespace ColdStartV13.V0808GainAllRowB2Prices
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackScaleConjugacy (Radii)
open ColdStartV13.VisitStackNativeLeaves (Realized)
open ColdStartV13.VisitRootMomentumInverse (primitiveWeight)
open ColdStartV13.ComparisonTableTree (rootRadius)
open ColdStartV13.V0808GainB2Pointwise (Certificate)
open ColdStartV13.V0808GainLiteralRootBook (RootMaterial)
open ColdStartV13.V0808GainAllChartBook (height Material node)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808GainB2SelectedAv (oldLikelihood)
open ColdStartV13.V0808GainUniformPhysicalTangent (uniform)
open ColdStartV13.V0808GainNativeWindowB2Charge (window)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.VisitLengthDensity (law)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

private theorem root_formula (C : Data d) {n : ℕ} {R : Radii n} {P : Program X n}
    (hP : Realized C.frame C.p1 R P) :
    match P with
    | .root τ f=>∀z : X×X,f z=z.2-∑j,primitiveWeight C.p C.p1 (2*τ) j •
        C.frame.force (rootRadius C.p j) (C.frame.rootSolve z.1 z.2 j)
    | .block ..=>True := by
  cases hP with
  | root v hv f hf =>
    intro z
    rw [show 2*(v/2)=v by ring]
    exact hf z
  | append => trivial

theorem root_cert (C : Data d) (H : C.H=h+1)
    (E : State d (M C.p h)≃State d (M C.p h)) (c : Fin (M C.p h)→ℝ)
    (τ : ℝ) (hRoot : RootMaterial C E c τ) (hPos : ∀y,(E y).1=y.1) :
    Certificate C H E := by
  obtain ⟨f,e,hEq,_,hEd,hτ,hPrim,_,hBook⟩ := hRoot
  have hRead (y : Tape X 0) : e y=VisitStackScaledPath.chart (.root τ f) y := by
    obtain ⟨j,hj⟩ := hBook (Measure.dirac (0:X))
    cases hj with
    | root t _ f' θ hθ _ _ => exact Prod.ext rfl (hθ y)
  have hA : 90≤C.A := by have := C.hA; omega
  obtain ⟨g,a,hReal,_,hSmooth,hWeight,hMix,_,hAi,hChart,_⟩ :=
    V0808GainPhysicalRootFibre.actual (depth:=h) hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode τ hτ
  have hEqG : g=f := funext fun z=>(root_formula C hReal z).trans (hPrim z).symm
  subst g
  have hAE : a=e := Equiv.ext (fun y=>(hChart y).trans (hRead y).symm)
  subst a
  rw [hEq] at hPos ⊢
  intro t ht u x z y b hb I iI ε
  exact V0808GainB2Pointwise.root C H τ f e hRead hEd hAi hReal hSmooth hWeight hMix hPos
    (t:=t) ht u x z y b hb (I:=I) ε

/-- Select B₂ from the *same* Book before any parameterized integration. -/
theorem certificate (C : Data d) (t : ℝ) (u : C.ClockChoice) (j : C.Idx)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ) (hMat : Material C t u j E c)
    (hP : ∀y,(E y).1=y.1) : Certificate C (height C) E := by
  cases j with
  | none => exact root_cert C (height C) E c t hMat hP
  | some j =>
    cases j with
    | none => exact V0808GainStarNativeB2.certificate C (height C) E c hMat
    | some j =>
      obtain ⟨i,b⟩ := j
      cases b with
      | none => exact root_cert C (height C) E c _ hMat hP
      | some p =>
        obtain ⟨a,k⟩ := p
        cases k with
        | none =>
          by_cases hh : a.1.val=0
          · simp only [Material,ite_eq_left hh] at hMat
            exact root_cert C (height C) E c _ hMat hP
          · simp only [Material,ite_eq_right hh] at hMat
            exact (V0808GainChronologicalB2Prices.entering_row C (height C) (node C i a)
              E c hMat).2.2.2.2
        | some b => exact (V0808GainChronologicalB2Prices.local_row C (height C)
            (node C i a) u b E c hMat).2.2.2.2

/-- Original sampled and survival charges, on one preselected chart on
each row, for all true history lengths, gains, precision brackets. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (u : C.ClockChoice) (j : C.Idx) :
    let S := State d (M C.p (C.H-1))
    ∃ (E : S≃S) (c : Fin (M C.p (C.H-1))→ℝ),Material C t u j E c ∧
    ∀ (depth : ℕ) (ξ : ℝ),0<ξ → ∀ (history : ℕ→ℝ×ℝ) (step : ℕ)
      (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞)
      (ζ : Reduction C.p C.H) (θ : Icc (0:ℝ) 1),
    let Λ := phaseLaw C.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
    let k := oldLikelihood C depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let ζθ := uniform ζ θ
    let τ := V0808GainSquareBills.τ C t j
    let V := fun s : ℝ=>∫⁻ p,∫⁻ y,window C (height C) E ζ θ k τ s (max 10 p) y
      ∂observed Λ ζθ s (max 10 p) (height C) E ∂bracketMeasure C.L
    (∫⁻s,V s ∂survivalMeasure d step)≤
      V0808GainSquareBills.P C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos ∧
    (∫⁻s,V s ∂law d step)≤
      V0808GainSquareBills.A C*ENNReal.ofReal C.a*V0808GainAvTail.bill C step Λ ν Ipos := by
  intro S
  obtain ⟨E,c,hMat,hE,hI,hP,_,hMove,_,_,_,_,_,_⟩ :=
    V0808GainAllChartBook.actual C ht u j
  refine ⟨E,c,hMat,?_⟩
  intro depth ξ hξ history step ν _ Ipos ζ θ Λ k hKL ζθ τ V
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment C.frame depth ξ history (step+1)).1
  have hB : Certificate C (height C) E := certificate C t u j E c hMat hP
  have hT : τ∈Icc (0:ℝ) (1/2) := V0808GainSquareBills.τ_mem C ht j
  have hτ : τ^2≤1 := (pow_le_pow_left₀ hT.1 hT.2 2).trans (by norm_num)
  exact ⟨V0808GainNativeHighCostSplit.scheduled_survival C (height C) E hE hI hP hB hMove
        depth hξ history step (τ:=τ) ht hτ u ν Ipos ζ θ hKL,
      V0808GainNativeWindowB2Charge.scheduled C (height C) E hE hI hP hB hMove
        depth hξ history step (τ:=τ) ht hτ u ν Ipos ζ θ hKL⟩

end
end ColdStartV13.V0808GainAllRowB2Prices
#assert_standard_axioms ColdStartV13.V0808GainAllRowB2Prices.certificate
#assert_standard_axioms ColdStartV13.V0808GainAllRowB2Prices.actual
