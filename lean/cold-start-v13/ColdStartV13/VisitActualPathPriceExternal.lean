import ColdStartV13.VisitActualPathHessianPrice
import ColdStartV13.KineticPhaseEntropyBudget

/-! Eq. (priceOU) after the actual momentum conditional at X and independent
source length averaging. The entropy term is precisely H−H_X. -/
namespace ColdStartV13.VisitActualPathPriceExternal
open MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace Filter Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualPriceFrame ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualSpareHistoryInterval ColdStartV13.VisitActualSpareFibreEntropy
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort
open scoped ENNReal ProbabilityTheory ContDiff
noncomputable section
variable {I Y T : Type*} [Fintype I] [Fintype T]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
local notation "X" => V I
local notation "γ" => (stdGaussian X)

def actualPathBracketPair (P : Measure X) [SFinite P] (J : X→L[ℝ]Y) (r : ℝ)
    {U : X→ℝ} {a : ℝ} {d : T→ℝ} (hW : ContDiff ℝ 2 (pathPotential U a d))
    (x : X) (A' : Y→T→X) (L : ℕ) : ℝ≥0∞×ℝ≥0∞ :=
  let B := pathFrame U a d hW x A'
  let K := standardizedBayes P J r
  let ν := (sourceRetainedJoint P J r).fst
  ((∫⁻ p, ∫⁻ A₀, ∑ i, directionalCurvaturePrice K (r^2) (adjointFrame B i) p A₀ ∂ν ∂bracketMeasure L),
   (∫⁻ p, ∫⁻ A₀, ∑ i, directionalMarkPrice K (r^2) (adjointFrame B i) p A₀ ∂ν ∂bracketMeasure L))

set_option maxHeartbeats 380000 in
theorem actual_path_priceOU_X_and_length (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (νX : Measure X) [IsProbabilityMeasure νX] (hPhase : klDiv Λ (νX.prod γ)≠⊤)
    (lengthLaw : Measure ℝ) [IsProbabilityMeasure lengthLaw]
    (J : ℝ→X→L[ℝ]Y) (hJ : ∀ s,(J s).adjoint.comp (J s)=ContinuousLinearMap.id ℝ X)
    (r : ℝ→ℝ) (hr : ∀ s,(r s)^2≤1/128) {κ a : ℝ} (hκ : 1≤κ) (ha : 0<a)
    {U : X→ℝ} (hU : ContDiff ℝ 1 U) (hSC : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : X) (hMode : ∀ x,U x₀≤U x)
    (d : ℝ→T→ℝ) (hd : ∀ s,(∑ i,(d s i)^2)<1)
    (A' : ℝ→X→Y→T→X) (hA' : ∀ s x i,Measurable (fun y => A' s x y i))
    (L : ℕ) (hL : 1≤L) :
    let P := endPoint L
    let G (s : ℝ) (x : X) := actualPathBracketPair (Λ.condKernel x) (J s) (r s)
      (path_potential_regular hκ ha (hd s) hU hSC hLip x₀ hMode).1 x (A' s x) L
    (∫⁻ s, ∫⁻ x, (G s x).1 ∂Λ.fst ∂lengthLaw) ≤ ENNReal.ofReal (8*(P+2)^2*Real.exp 3)*
      ((∫⁻ s, ∫⁻ x, (G s x).2 ∂Λ.fst ∂lengthLaw) +
       ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ))) *
        ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal)) := by
  intro P G
  let C := ENNReal.ofReal (8*(P+2)^2*Real.exp 3)
  let τ := ENNReal.ofReal (10*a*(P+2)*Real.exp (1-100*(L:ℝ)))
  let K := fun x : X => klDiv (Λ.condKernel x) γ
  let D := klDiv Λ (Λ.fst.prod γ)
  have hPhaseD := phase_conditional_entropy_eq Λ νX γ hPhase
  have hDfin : D≠⊤ := hPhaseD.2.1
  have hDconv : D = ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal) := by
    rw [←hPhaseD.2.2,ENNReal.ofReal_toReal hDfin]
  have hInt : (∫⁻ x, K x ∂Λ.fst)=D := by
    have h := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel)
      (η:=Kernel.const X γ)
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at h
    simpa only [K,D,Kernel.const_apply] using h.symm
  have hMK : Measurable K := by
    simpa only [K,Kernel.const_apply] using
      (Kernel.measurable_klDiv Λ.condKernel (Kernel.const X γ))
  have hA := ae_lt_top hMK (hInt.symm ▸ hDfin)
  have hmTK : Measurable (fun x : X => τ*K x) := measurable_const.mul hMK
  have hEach (s : ℝ) :
      (∫⁻ x, (G s x).1 ∂Λ.fst) ≤ C*((∫⁻ x, (G s x).2 ∂Λ.fst)+τ*D) := by
    rw [←hInt,←lintegral_const_mul _ hMK,←lintegral_add_right _ hmTK,
      ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [hA] with x hx
    exact actual_path_Hj_priceOU (Λ.condKernel x) (J s) (hJ s) (hr s) hκ ha hx.ne
      hU hSC hLip x₀ hMode x (d s) (hd s) (A' s x) (hA' s x) L hL
  have hLenM : Measurable (fun _ : ℝ => τ*D) := measurable_const
  change _ ≤ C*((∫⁻ s,∫⁻ x, (G s x).2 ∂Λ.fst ∂lengthLaw)+τ*
    ENNReal.ofReal ((klDiv Λ (νX.prod γ)).toReal-(klDiv Λ.fst νX).toReal))
  rw [←hDconv,
    show τ*D = ∫⁻ _ : ℝ, τ*D ∂lengthLaw by rw [lintegral_const,measure_univ,mul_one],
    ←lintegral_add_right _ hLenM,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono hEach

end
end ColdStartV13.VisitActualPathPriceExternal
open ColdStartV13.VisitActualPathPriceExternal
