import ColdStartV13.VisitActualPhysicalCurvature
import ColdStartV13.ClockActualSurvivalRows
import ColdStartV13.VisitCoefficientPrecisionCeiling
import ColdStartV13.VisitTerminalPhaseBudget
import ColdStartV13.V0808OldBracketMeasurable
import ColdStartV13.StandardAxiomAudit

/-! A finite bound on the actual bracket K-score without exchanging
the conditional position and precision integrals. Same H_* Hessian
and same projected source as the existing actual physical price. -/
namespace ColdStartV13.V0808GainPathBracketFinite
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
variable {I Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

/-- Literal conditional factor of the existing actual_path_mark_energy
proof, used only under phase's exact entropy disintegration. -/
theorem fibre (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ γ≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r κ a : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (x : X) (A' : Y→T→X) (hA' : ∀ i,Measurable (fun y=>A' y i))
    {p : ℝ} (hp : 10≤p) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    let ρ := (sourceRetainedJoint μ J r).fst
    let K := standardizedBayes μ J r
    let B := pathFrame U a d W x A'
    (∫⁻ A₀,∑ i,directionalMarkPrice K (r^2) (adjointFrame B i) p A₀ ∂ρ)≤
      ENNReal.ofReal (5*a*p)*klDiv μ γ := by
  let : MeasurableSpace (X→L[ℝ]X) := borel _
  let : BorelSpace (X→L[ℝ]X) := ⟨rfl⟩
  intro W ρ K B
  have hr1 : r^2<1 := by linarith
  let : IsMarkovKernel K := standardizedBayes_markov μ J hr1
  have hB := path_frame_actual_facts hκ ha hd hU hSC hLip x₀ hMode x A' hA'
  have hK := (actual_retained_conditional_entropy μ J hJ hr1).1
  exact spare_history_mark_endpoint K ρ (klDiv μ γ) hKL hK (sq_nonneg r) hr hp ha.le
    (fun i=>adjointFrame B i) (by
      intro y F
      rw [adjoint_frame_parseval B y F]
      let z := (toDual ℝ X).symm F
      have hZ : ‖z‖=‖F‖ := (toDual ℝ X).symm.norm_map F
      have hN := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
        ((B y).le_opNorm z)
      rw [mul_pow,hZ] at hN
      exact hN.trans (mul_le_mul_of_nonneg_right (hB.2.1 y) (sq_nonneg _)))

theorem bracket_at (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ γ≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    {r κ a : ℝ} (hr : r^2≤1/128) (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (x : X) (A' : Y→T→X) (hA' : ∀ i,Measurable (fun y=>A' y i))
    (L : ℕ) (hL : 1≤L) (P : ℝ)
    (hP : ∀ᵐ p ∂bracketMeasure L,max 10 p≤P) :
    let W := (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1
    (actualPathBracketPair μ J r W x A' L).2≤ENNReal.ofReal (5*a*P)*klDiv μ γ := by
  intro W
  let D := ENNReal.ofReal (5*a*P)
  let ρ := (sourceRetainedJoint μ J r).fst
  let K := standardizedBayes μ J r
  let B := pathFrame U a d W x A'
  let F : ℝ→ℝ≥0∞ := fun p=>∫⁻ A₀,∑ i,directionalMarkPrice K (r^2) (adjointFrame B i) p A₀ ∂ρ
  let Br := bracketMeasure (L:ℝ)
  let : IsProbabilityMeasure Br := V0808OldBracketL1.bracket_probability (by exact_mod_cast hL)
  have hForm : (actualPathBracketPair μ J r W x A' L).2=(∫⁻ p,F p ∂Br) := rfl
  rw [hForm]
  have hF (p : ℝ) : F p=F (max 10 p) := by
    unfold F
    simp only [directionalMarkPrice,← max_assoc,max_self]
  calc
    _ ≤ ∫⁻ _ : ℝ,D*klDiv μ γ ∂Br := by
      apply lintegral_mono_ae
      filter_upwards [hP] with p hp
      have hOne : F (max 10 p) ≤ ENNReal.ofReal (5*a*max 10 p)*klDiv μ γ :=
        fibre μ hKL J hJ hr hκ ha hU hSC hLip x₀ hMode d hd x A' hA' (le_max_left 10 p)
      have hCap : ENNReal.ofReal (5*a*max 10 p)≤D :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp (by positivity))
      rw [hF p]
      exact hOne.trans (mul_le_mul' hCap le_rfl)
    _ = _ := by simp only [lintegral_const,measure_univ,mul_one,D]

#print axioms fibre
#print axioms bracket_at
end
end ColdStartV13.V0808GainPathBracketFinite


/-! A finite bound on the actual bracket K-score without exchanging
the conditional position and precision integrals. Same H_* Hessian
and same projected source as the existing actual physical price. -/
namespace ColdStartV13.V0808GainPathBracketFinite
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
end ColdStartV13.V0808GainPathBracketFinite
#assert_standard_axioms ColdStartV13.V0808GainPathBracketFinite.fibre
#assert_standard_axioms ColdStartV13.V0808GainPathBracketFinite.bracket_at
#assert_standard_axioms ColdStartV13.V0808GainPathBracketFinite.phase_bracket
