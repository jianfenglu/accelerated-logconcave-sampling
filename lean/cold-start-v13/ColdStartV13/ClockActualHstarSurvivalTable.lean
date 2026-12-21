import ColdStartV13.ClockWholePathPrice
import ColdStartV13.ClockSelectedTableTail
/-! §6.2: simultaneous actual discrete, initial, and local scalar-flow Hessian price under one Ω bracket. -/
namespace ColdStartV13.ClockPathSpareRieszBank
open Set Filter MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.V13PosteriorForce
open ColdStartV13.VisitMomentumRegression ColdStartV13.VisitSparePrecisionSpeed
open ColdStartV13.RetainedWarmLikelihood ColdStartV13.VisitSourceSpareScoreProjection
open ColdStartV13.VisitActualSpareInterval ColdStartV13.VisitActualSpareHistoryInterval
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitPositionHessianRoot ColdStartV13.GaussianHilbertSchmidt
open ColdStartV13.ClockPhysicalAxisIntegralPrice ColdStartV13.ClockActualAxisMeanPrice
open scoped ENNReal NNReal ContDiff InnerProduct
noncomputable section
variable {I : Type} {Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "N" => Fin (Module.finrank ℝ X)


open ColdStartV13.ClockActualSurvivalRows ColdStartV13.VisitPrecisionAverage InformationTheory
local notation "γ" => stdGaussian X
theorem actual_Hstar_survival_table {B : Type*} [Fintype B]
    (d₀ k : ℕ) (t : ℝ) (ht₀ : 0≤t) (ht₁ : t≤1)
    (tj : B→ℝ) {c : ℝ} (hc : 0<c) (hj : ∀ j,c≤tj j)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    (J : Option B→ℝ→X→L[ℝ]Y)
    (hJ : ∀ j s,(J j s).adjoint.comp (J j s)=ContinuousLinearMap.id ℝ X)
    (r : Option B→ℝ→ℝ) (hr : ∀ j s,(r j s)^2≤1/128)
    {κ a : ℝ} (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : Option B→ℝ→T→ℝ) (hd : ∀ j s,(∑ i,(d j s i)^2)<1)
    (A' : Option B→ℝ→X→Y→T→X)
    (hA : ∀ j s x i,Measurable (fun y => A' j s x y i))
    (L : ℕ) (hL : 1≤L)
    (ax : ∀ j s, X→Option (LocalAxis U a (pathRadius (d j s)))) :

    let μ := ClockSurvivalTablePrice.survivalMeasure d₀ k
    let hW := fun j s => (path_potential_regular hκ ha (hd j s) hU hSC hLip x₀ hMode).1
    let Z := fun j s => (phasePrices Λ (J j s) (r j s) (hW j s) (A' j s) L).2
    let F := fun j s => wholeRow Λ (J j s) (r j s) (hW j s) (A' j s) L (ax j s)
    let P := endPoint L
    let C := (3:ℝ≥0∞)*(1+ENNReal.ofReal (8*(P+2)^2*Real.exp 3))
    let τ := ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ)))
    let K := ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)
    let w : Option B→ℝ≥0∞ := fun j => j.elim (ENNReal.ofReal (t^2)) (fun _ => 1)
    let θ : Option B→ℝ≥0∞ := fun j => ENNReal.ofReal ((j.elim t tj)^2)
    let M := ⨆ j, θ j*(∫⁻ s, Z j s ∂μ)
    let D := ENNReal.ofReal (max 1 (c^2)⁻¹)
    let bound := (Fintype.card (Option B) : ℝ≥0∞)*(D*M+C*(D*M+τ*K))
    (∑ j,w j*(∫⁻ s,F j s ∂μ)) ≤ bound ∧
      ((∀ j, AEMeasurable (Z j) μ) →
      (∫⁻ s, (∑ j : B,F (some j) s)+ENNReal.ofReal (t^2)*F none s ∂μ) ≤ bound) := by
  classical
  intro μ hW Z F P C τ K w θ M D bound
  have hC : C≠⊤ := ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)
  have hf (j : Option B) (s : ℝ) : F j s ≤ C*(Z j s+τ*K) :=
    actual_whole_row_price Λ νX hPhase (J j s) (hJ j s) (r j s) (hr j s) hκ ha hU hSC hLip x₀ hMode
      (d j s) (hd j s) (A' j s) (hA j s) L hL (ax j s)
  constructor
  · have h := ClockSurvivalUpperTable.sum_of_row_prices d₀ k Z F t ht₀ ht₁ tj hc hj hC hf
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_right (self_le_add_left _ _) _
  · intro hZ
    have h := ClockSurvivalUpperTable.upper_table d₀ k Z F t ht₀ ht₁ tj hc hj hC hZ hf
    apply le_trans _ h
    apply lintegral_mono
    intro s
    apply add_le_add
    · exact Finset.sum_le_sum (fun j _ => self_le_add_left _ _)
    · exact mul_le_mul_right (self_le_add_left _ _) _

/-- In the preceding theorem K is the genuine entropy gap. The source
tail estimate tau <= E*xi can be taken from selected_entropy_tail_xi on
the selected moderate schedule, with E=10*(p*+2). -/
theorem table_budget_in_T (nC D M C τ K E ξ Iscore ε : ℝ≥0∞) (hτ : τ≤E*ξ) :
    nC*(D*M+C*(D*M+τ*K)) ≤ nC*(D+C*(D+E))*(M+Iscore+ξ*K+ε^2) := by
  let T := M+Iscore+ξ*K+ε^2
  have hM : M≤T := by dsimp [T]; exact (self_le_add_right _ _).trans ((self_le_add_right _ _).trans (self_le_add_right _ _))
  have hK : ξ*K≤T := by dsimp [T]; exact (self_le_add_left _ _).trans (self_le_add_right _ _)
  have hτK : τ*K≤E*T := (mul_le_mul_left hτ K).trans ((mul_assoc E ξ K).le.trans (mul_le_mul_right hK E))
  change _ ≤ nC*(D+C*(D+E))*T
  rw [mul_assoc nC _ T,add_mul,mul_assoc C _ T,add_mul]
  exact mul_le_mul_right (add_le_add (mul_le_mul_right hM D) (mul_le_mul_right (add_le_add (mul_le_mul_right hM D) hτK) C)) nC

theorem selected_budget_in_T {A cutoff d : ℕ} {κ ε : ℝ}
    (hAB : 16*(cutoff+10)≤A) (hκ : 1≤κ) (hκu : κ≤Precision.size d ε ^ cutoff)
    (nC D M C K Ipos : ℝ≥0∞) :
    let s := Precision.depthExponent A (Precision.size d ε)
    let k := 2^s
    let L := Precision.bits A k s
    let P := endPoint L
    let E := ENNReal.ofReal (10*(P+2))
    let τ := ENNReal.ofReal (10*Precision.a A k*(P+2)*Real.exp (1-100*(L:ℝ)))
    let ξ := ENNReal.ofReal (Precision.ξ A k κ)
    let ε₀ := ENNReal.ofReal (Precision.ε₀ A k)
    nC*(D*M+C*(D*M+τ*K)) ≤ nC*(D+C*(D+E))*(M+Ipos+ξ*K+ε₀^2) := by
  intro s k L P E τ ξ ε₀
  have h := ClockSelectedTableTail.selected_entropy_tail_xi (d:=d) hAB hκ hκu
  have hE : 0≤10*(P+2) := by dsimp [P,endPoint]; positivity
  have hτ : τ≤E*ξ := by
    change ENNReal.ofReal _≤ENNReal.ofReal _*ENNReal.ofReal _
    rw [←ENNReal.ofReal_mul hE]
    exact ENNReal.ofReal_le_ofReal h
  exact table_budget_in_T nC D M C τ K E ξ Ipos ε₀ hτ

end
end ColdStartV13.ClockPathSpareRieszBank
