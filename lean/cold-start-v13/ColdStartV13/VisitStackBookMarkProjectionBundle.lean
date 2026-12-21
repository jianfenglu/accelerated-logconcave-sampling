import ColdStartV13.VisitStackMarkAffineness
import ColdStartV13.VisitStackBookLagAssembly

namespace ColdStartV13.VisitStackBookMarkAffine
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackBookLagStep ColdStartV13.VisitStackActualReferenceProduct
open ColdStartV13.VisitStackBookLagAssembly ColdStartV13.VisitStackLocalLagLift
open ColdStartV13.VisitStackActualGainLag ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.VisitStackPaidLagPacking ColdStartV13.VisitStackLocalReferenceFactor ColdStartV13.VisitStackBookSourceSmooth
open ColdStartV13.VisitStackMarkAffineness
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "T" => Tape X n
local notation "B" => X×X

/-- Every literal marked row in the strict physical Book can be
constructed as intercept plus a continuous linear function of the
same raw covector. No independent position score enters the row. -/
theorem actual {ν : Measure X} {R : Radii n} {P : Program X n} {ρ : ℝ}
    {e : T≃T} {j : Fin (n+1)→T→ℝ} (D : Book ν R P ρ e j) :
    ∀ y : T, ∃ (a : ReadIdx n→X) (L : ReadIdx n→(T→L[ℝ]ℝ)→L[ℝ]X),
      ∀ p : T→L[ℝ]ℝ, Marked ν R P e j y p (fun i=>a i+L i p) := by
  induction D with
  | root t ht f θ hθ hF hI =>
    intro y
    let b := fun x=>(θ x).toEquiv
    let z := (VisitStackLocalLagLift.chart b).symm y
    let J := rootLog ν t θ
    let A := (ContinuousLinearMap.compL ℝ X (X×X) ℝ).flip (ContinuousLinearMap.inr ℝ X X)
    let a := rootPaid (mark b J z 0)
    let L := fun i=>((paidRoot i).comp (slope b z)).comp A
    refine ⟨a,L,fun p=>?_⟩
    have h : (fun i : Bool=>a i+L i p)=rootPaid (mark b J z (A p)) := by
      funext i
      exact (VisitStackMarkAffineness.root b J z i (A p)).symm
    exact h.symm ▸ (Marked.root (μ:=ν) t f θ y p)
  | @append n R P r c j D hc hr g₁ g₂ hg f θ hθ hF hI ih =>
    intro y
    obtain ⟨a,L,h⟩ := ih y.1
    let E := extend c (center P) (fun x=>(θ x).toEquiv)
    let z := (center P y.1,(E.symm y).2)
    let A := (ContinuousLinearMap.compL ℝ (Tape X n) (Tape X (n+1)) ℝ).flip
      (ContinuousLinearMap.inl ℝ (Tape X n) B)
    let C := (ContinuousLinearMap.compL ℝ B (Tape X (n+1)) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Tape X n) B)
    let b := appendMarks a (pairPaid r (pairMark ν r g₁ g₂ θ z 0))
    let Q (i : ReadIdx (n+1)) : ((Tape X (n+1))→L[ℝ]ℝ)→L[ℝ]X :=
      Sum.elim (fun i=>(L i).comp A)
        (fun k=>((paidPair r k).comp (slope (fun x=>(θ x).toEquiv) z)).comp C) i
    refine ⟨b,Q,fun p=>?_⟩
    have hEq : (fun i=>b i+Q i p) =
        appendMarks (fun i=>a i+L i (rawPrefix p)) (pairPaid r (pairMark ν r g₁ g₂ θ z (rawTail p))) := by
      funext i
      change ReadIdx n⊕Option Bool at i
      cases i with
      | inl i => rfl
      | inr i =>
        exact (VisitStackMarkAffineness.pair ν r g₁ g₂ θ z i (rawTail p)).symm
    rw [hEq]
    exact Marked.append hr g₁ g₂ f θ y p _ (h (rawPrefix p))
end
end ColdStartV13.VisitStackBookMarkAffine
#print axioms ColdStartV13.VisitStackBookMarkAffine.actual

namespace ColdStartV13.VisitStackMarkFibreProjection
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackScaledReadRows
open ColdStartV13.VisitStackScaledPath ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackActualReferenceProduct ColdStartV13.VisitStackBookLagAssembly
open ColdStartV13.VisitStackBookMarkAffine
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {d n : ℕ}
local notation "X" => Space d
local notation "T" => Tape X n

/-- On a fixed original retained fibre, the lower precision mark is
the average of higher marks whenever its physical raw covector is.
This does not assume independence or identify a new source law. -/
theorem actual {ν : Measure X} {R : Radii n} {P : Program X n} {ρ : ℝ}
    {e : T≃T} {j : Fin (n+1)→T→ℝ} (B : Book ν R P ρ e j)
    (y : T) (γ : Measure Ω) [IsProbabilityMeasure γ]
    (p : Ω→(T→L[ℝ]ℝ)) (hp : Integrable p γ) :
    ∃ M : Ω→ReadIdx n→X,
      (∀ i,Integrable (fun w=>M w i) γ) ∧
      (∀w,Marked ν R P e j y (p w) (M w)) ∧
      Marked ν R P e j y (∫ w,p w ∂γ) (fun i=>∫ w,M w i ∂γ) := by
  obtain ⟨a,L,h⟩ := VisitStackBookMarkAffine.actual B y
  let M := fun w i=>a i+L i (p w)
  have hM (i : ReadIdx n) : Integrable (fun w=>M w i) γ :=
    (integrable_const (a i)).add ((L i).integrable_comp hp)
  refine ⟨M,hM,fun w=>h (p w),?_⟩
  have hInt : (fun i=>∫ w,M w i ∂γ) = fun i=>a i+L i (∫ w,p w ∂γ) := by
    funext i
    change (∫ w,a i+L i (p w) ∂γ)=_
    rw [integral_add (integrable_const (a i)) ((L i).integrable_comp hp),integral_const,
      Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
    exact congrArg (fun q : X=>a i+q) ((L i).integral_comp_comm hp)
  rw [hInt]
  exact h _
end
end ColdStartV13.VisitStackMarkFibreProjection
#print axioms ColdStartV13.VisitStackMarkFibreProjection.actual
