import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMatrixJets
import ColdStartV13.V0808GainChronologicalScoreRegularity
import ColdStartV13.V0808GainHeldMarkRegularity

/-! All qualitative Regular fields for the actual two lower angular
marks. The one joint Borel premise is the exact a.e.-side normalized
mark measurability already furnished by NativeWindowProjection. -/
namespace ColdStartV13.V0808GainChronologicalMarkRegularity
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (body)
open ColdStartV13.VisitStackAuxiliaryColumnIdentity (physicalCoeffs)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitTerminalAllNodeFiniteJets (FiniteJet)
open ColdStartV13.VisitStackPriceCalculus (Priced)
open ColdStartV13.V0808PaidGainHessian (prior)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw length baseLaw)
open ColdStartV13.ComparisonPhysicalDraws (frozenImpulse)
open ColdStartV13.ComparisonMomentStep (beforeNoiseLaw)
open ColdStartV13.V0808CanonicalOldLikelihood (canonical)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitHardPolynomialInputs (C1Poly c1poly_fst)
open ColdStartV13.V0808GainChronologicalMixedMarks
  (affineOne affineTwo offsetOne offsetTwo direction firstMark secondMark)
open scoped ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "N" C:max => (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "S" C:max => State d (M (Data.p C) h)

def MarkJets {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G]
    (a : ℝ) (φ : ℝ→Y→G) : Prop :=
  Measurable (Function.uncurry φ) ∧ (∀p,ContDiff ℝ 2 (φ p)) ∧ (∀p,C1Poly (φ p)) ∧
    ∃k : ℕ,∃B≥0,∀p∈Icc a (a+1),∀z,‖fderiv ℝ (φ p) z‖≤B*(1+‖z‖)^k

theorem actual (C : Data d) (H : C.H=h+1) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {ξ : ℝ} (hξ : 0<ξ) (ζ : Reduction C.p C.H)
    (u : Fin (Total C.p (h+1))→ℝ) {s r a v : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hr : 0<r) (hr₁ : r≤1) (ha : 10≤a) (hav : a+1≤v)
    (E : S C≃S C) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hFE : ∀k,FiniteJet k (E : S C→S C)) (hFI : ∀k,FiniteJet k (E.symm : S C→S C))
    (hPE : Priced E) (hPI : Priced E.symm)
    (D : A C→L[ℝ]X) (I : A C→L[ℝ]A C)
    (hX : ∀y,(E y).1=y.1) (hD : ∀x,D (atom (Fin.last (N C)) x).2=0)
    (hSp : ∀y,peek (Fin.last (N C)) (E y)=peek (Fin.last (N C)) y)
    (hShift : ∀y x,E (y+atom (Fin.last (N C)) x)=E y+atom (Fin.last (N C)) x)
    (y : A C) :
    let ℓ := length (history step).1 (history step).2
    let P := beforeNoiseLaw (phaseLaw C.frame h ξ history step) (baseLaw C.p (h+1) d) ℓ
      (frozenImpulse C.frame h (history step).1 (history step).2)
    let k := canonical P ℓ ξ
    let ζ₀ := (H ▸ ζ : Reduction C.p (h+1))
    let j := Fin.last (N C)
    let Z := fun p z=>let q := max 10 p
      observedMark (k q) q (column ζ₀ s q) E (fibreMap j y z)
    let F₁ := fun p z=>let q := max 10 p
      firstMark (prior C) (r^2) D E (k q) (column ζ₀ s q) (direction ζ₀ u s q) q (fibreMap j y z)
    let F₂ := fun p z=>let q := max 10 p
      secondMark (prior C) (r^2) D E I (k q) (column ζ₀ s q) (fibreMap j y z)
    Measurable (Function.uncurry Z) → MarkJets a F₁ ∧ MarkJets a F₂ := by
  intro ℓ P k ζ₀ j Z F₁ F₂ hZ
  let η := Fin.snoc (α:=fun _ : Fin (N C+1)=>ℝ) (physicalCoeffs ζ₀ s) 0
  let η' := Fin.snoc (α:=fun _ : Fin (N C+1)=>ℝ)
    (fun i : Fin (N C)=>u (body (p:=C.p) (h:=h) i)) 0
  let A₁ := fun x : X=>affineOne E η η' (x,y)
  let A₂ := fun x : X=>affineTwo E I η (x,y)
  let B₁ := fun x : X=>offsetOne (prior C) (r^2) D E η' (x,y)
  let B₂ := fun x : X=>offsetTwo (prior C) (r^2) D E I (x,y)
  have hk := (V0808CanonicalOldLikelihood.actual C.frame h hξ history step).2
  have e₁ : F₁=fun p z=>B₁ z.1+A₁ z.1 (Z p z) := by
    funext p z
    have hp : 10≤max 10 p := le_max_left _ _
    exact (V0808GainChronologicalMixedMarks.read (prior C) (sq_pos_of_pos hr) D I E hE hI hX hD
      hSp hShift ζ₀ u s (k (max 10 p)) (hk _ hp).1 (hk _ hp).2.1 hp y z).1
  have e₂ : F₂=fun p z=>B₂ z.1+A₂ z.1 (Z p z) := by
    funext p z
    have hp : 10≤max 10 p := le_max_left _ _
    exact (V0808GainChronologicalMixedMarks.read (prior C) (sq_pos_of_pos hr) D I E hE hI hX hD
      hSp hShift ζ₀ u s (k (max 10 p)) (hk _ hp).1 (hk _ hp).2.1 hp y z).2
  rw [e₁,e₂]
  obtain ⟨hA₁,hA₂,_⟩ := V0808GainChronologicalMatrixJets.actual E hFE hFI I I η η' y
  obtain ⟨hB₁,_⟩ := V0808GainChronologicalMatrixJets.offset_actual C hr hr₁ E hFE hFI
    hPE hPI D I η' y
  have hB₂' := (V0808GainChronologicalMatrixJets.offset_actual C hr hr₁ E hFE hFI hPE hPI D I η y).2
  obtain ⟨hZC,hZU⟩ := V0808GainChronologicalScoreRegularity.actual (v:=v) C H history step hξ ζ hs ha E hFI y
  exact ⟨V0808GainHeldMarkRegularity.actual a v hav (A₁ ∘ Prod.fst) (B₁ ∘ Prod.fst)
      (hA₁.1.comp contDiff_fst) (hB₁.1.comp contDiff_fst) (c1poly_fst hA₁.2) (c1poly_fst hB₁.2)
      Z hZ (fun p=>(hZC p).1) (fun p=>(hZC p).2) hZU,
    V0808GainHeldMarkRegularity.actual a v hav (A₂ ∘ Prod.fst) (B₂ ∘ Prod.fst)
      (hA₂.1.comp contDiff_fst) (hB₂'.1.comp contDiff_fst) (c1poly_fst hA₂.2) (c1poly_fst hB₂'.2)
      Z hZ (fun p=>(hZC p).1) (fun p=>(hZC p).2) hZU⟩

end
end ColdStartV13.V0808GainChronologicalMarkRegularity
#assert_standard_axioms ColdStartV13.V0808GainChronologicalMarkRegularity.actual
