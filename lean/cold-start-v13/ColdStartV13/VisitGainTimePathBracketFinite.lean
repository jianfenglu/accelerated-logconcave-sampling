import ColdStartV13.VisitGainTimePathScoreFinite

/-! A finite bound on the actual bracket K-score without exchanging
the conditional position and precision integrals. Same H_* Hessian
and same projected source as the existing actual physical price. -/
namespace ColdStartV13.VisitGainTimePathBracketFinite
open Set Filter MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitPrecisionAverage
open ColdStartV13.VisitSpareEndpointScore ColdStartV13.KineticPhaseEntropyBudget
open ColdStartV13.TauCetiPort ColdStartV13.VisitActualPathPriceExternal
open ColdStartV13.ClockActualSurvivalRows (phasePrices)
open ColdStartV13.OuterTableColumns
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
variable {D : ℕ} {Y T : Type*} [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V (Fin D)
local notation "γ" => (stdGaussian X)

theorem phase_bracket (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X)
    [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod γ)≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r κ a : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (A' : X→Y→T→X) (hA' : ∀ x i,Measurable (fun y=>A' x y i))
    (L : ℕ) (hL : 1≤L) (P : ℝ)
    (hP : ∀ᵐ p ∂bracketMeasure L,max 10 p≤P) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    (phasePrices Λ J r W A' L).2≤ENNReal.ofReal (5*a*P)*
      ENNReal.ofReal ((klDiv Λ (ν.prod γ)).toReal-(klDiv Λ.fst ν).toReal) := by
  intro W
  let D := ENNReal.ofReal (5*a*P)
  let G : X→ℝ≥0∞ := fun x=>(actualPathBracketPair (Λ.condKernel x) J r W x (A' x) L).2
  have hCond (x : X) (hx : klDiv (Λ.condKernel x) γ≠⊤) :
      G x ≤ D*klDiv (Λ.condKernel x) γ :=
    bracket_at (Λ.condKernel x) hx J hJ hr hκ ha hU hSC hLip x₀ hMode d hd x (A' x) (hA' x)
      L hL P hP
  have hConditions : ∀ᵐ x ∂Λ.fst,klDiv (Λ.condKernel x) γ≠⊤ →
      G x ≤ 2*0 + D*klDiv (Λ.condKernel x) γ :=
    ae_of_all _ (fun x hx=>by simpa only [mul_zero,zero_add] using hCond x hx)
  have h := VisitTerminalPhaseBudget.phase Λ ν hKL G (fun _=>0) D hConditions
  change (∫⁻ x,G x ∂Λ.fst)≤_
  simpa only [lintegral_zero,mul_zero,zero_add,D] using h

#print axioms phase_bracket
end
end ColdStartV13.VisitGainTimePathBracketFinite
