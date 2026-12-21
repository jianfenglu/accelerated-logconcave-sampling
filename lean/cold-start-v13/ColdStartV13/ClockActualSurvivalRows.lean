import ColdStartV13.ClockSurvivalUpperTable
import ColdStartV13.VisitActualPathPriceExternal

/-! The literal path-Hessian operator, same Λ and independent survival bracket. -/

namespace ColdStartV13.ClockActualSurvivalRows
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.OuterTableColumns ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockSurvivalTablePrice ColdStartV13.ClockSurvivalUpperTable
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
variable {I Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

/-- The actual Q and z prices on one selected path, after averaging over the
conditional momentum at the selected X, its retained array and precision. -/
def phasePrices (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (J : X→L[ℝ]Y) (r : ℝ) {U : X→ℝ} {a : ℝ} {d : T→ℝ}
    (hW : ContDiff ℝ 2 (pathPotential U a d)) (A' : X→Y→T→X) (L : ℕ) : ℝ≥0∞×ℝ≥0∞ :=
  let G := fun x : X => actualPathBracketPair (Λ.condKernel x) J r hW x (A' x) L
  ((∫⁻ x, (G x).1 ∂Λ.fst),(∫⁻ x, (G x).2 ∂Λ.fst))

theorem same_Hj_pointwise (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    (J : X→L[ℝ]Y) (hJ : J.adjoint.comp J=ContinuousLinearMap.id ℝ X)
    (r : ℝ) (hr : r^2≤1/128) {κ a : ℝ} (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x) (d : T→ℝ) (hd : (∑ i,(d i)^2)<1)
    (A' : X→Y→T→X) (hA : ∀ x i,Measurable (fun y => A' x y i))
    (L : ℕ) (hL : 1≤L) :
    let P := endPoint L
    let G := phasePrices Λ J r (path_potential_regular hκ ha hd hU hSC hLip x₀ hMode).1 A' L
    G.1 ≤ ENNReal.ofReal (8*(P+2)^2*Real.exp 3)*(G.2+
      ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ))) *
        ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)) := by
  have H := actual_path_priceOU_X_and_length Λ νX hPhase (Measure.dirac (0:ℝ))
    (fun _ => J) (fun _ => hJ) (fun _ => r) (fun _ => hr) hκ ha hU hSC hLip x₀ hMode
    (fun _ => d) (fun _ => hd) (fun _ => A') (fun _ => hA) L hL
  simpa only [phasePrices, lintegral_dirac] using H

/-- The simultaneous survival-price inequality for every selected actual
path Hessian, including the independent choice of initial clock time. The
first conclusion requires no length measurability. To put the array sum
inside Ω, only the ordinary scalar K_j length measurability is used. -/
theorem actual_path_Hj_survival_table {B : Type*} [Fintype B]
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
    (L : ℕ) (hL : 1≤L) :
    let μ := ClockSurvivalTablePrice.survivalMeasure d₀ k
    let G := fun j s => phasePrices Λ (J j s) (r j s)
      (path_potential_regular hκ ha (hd j s) hU hSC hLip x₀ hMode).1 (A' j s) L
    let P := endPoint L
    let C := ENNReal.ofReal (8*(P+2)^2*Real.exp 3)
    let R := ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ))) *
      ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)
    let w : Option B→ℝ≥0∞ := fun j => j.elim (ENNReal.ofReal (t^2)) (fun _ => 1)
    let θ : Option B→ℝ≥0∞ := fun j => ENNReal.ofReal ((j.elim t tj)^2)
    let M := ⨆ j, θ j*(∫⁻ s, (G j s).2 ∂μ)
    let D := ENNReal.ofReal (max 1 (c^2)⁻¹)
    let bound := (Fintype.card (Option B) : ℝ≥0∞)*(D*M+C*(D*M+R))
    (∑ j, w j*((∫⁻ s,(G j s).2 ∂μ)+(∫⁻ s,(G j s).1 ∂μ))) ≤ bound ∧
      ((∀ j, AEMeasurable (fun s => (G j s).2) μ) →
      (∫⁻ s, (∑ j : B, ((G (some j) s).2+(G (some j) s).1))+
        ENNReal.ofReal (t^2)*((G none s).2+(G none s).1) ∂μ) ≤ bound) := by
  intro μ G P C R w θ M D bound
  let Z := fun j s => (G j s).2
  let Q := fun j s => (G j s).1
  have hOU (j : Option B) (s : ℝ) : Q j s ≤ C*(Z j s+R) :=
    same_Hj_pointwise Λ νX hPhase (J j s) (hJ j s) (r j s) (hr j s) hκ ha hU hSC hLip
      x₀ hMode (d j s) (hd j s) (A' j s) (hA j s) L hL
  exact ⟨sum_of_row_prices d₀ k Z Q t ht₀ ht₁ tj hc hj ENNReal.ofReal_ne_top hOU,
    fun hZ => upper_table d₀ k Z Q t ht₀ ht₁ tj hc hj ENNReal.ofReal_ne_top hZ hOU⟩

end
end ColdStartV13.ClockActualSurvivalRows
