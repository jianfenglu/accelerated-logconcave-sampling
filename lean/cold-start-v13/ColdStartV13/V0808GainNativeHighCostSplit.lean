import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainNativeWindowB2Charge
import ColdStartV13.V0808GainB2SelectedOmega
import ColdStartV13.VisitNativeF2ActualHighScore

/-! Match the actual upper weighted norm to the unchanged B2 charge.
The diagonal, finite precision, uniform reduction, observed array side,
and genuinely normalized old score are the ones of the existing
same-chart gain window. Only the unaugmented static term is left. -/
namespace ColdStartV13.V0808GainNativeHighCostSplit
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGramGeometry (hsSq hs_nonneg)
open ColdStartV13.VisitMomentumCurvatureContraction (weightedScore)
open ColdStartV13.VisitClockCurvatureInput (weighted_momScore_eq)
open ColdStartV13.VisitRetainedLikelihoodBridge (relativeJointLog)
open ColdStartV13.VisitPositionMixedScore (momScore)
open ColdStartV13.VisitNativeAugmentedTest (intoN tested_budget)
open ColdStartV13.VisitPositionAugmentedHessian (hNRoot)
open ColdStartV13.VisitPositionHessianRoot (hessianRoot)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.V0808GainB2IntegratedGeometry (spare compact_spare)
open ColdStartV13.V0808GainNativeWindowB2Charge (physicalW fixedArray window)
open ColdStartV13.V0808GainUniformPhysicalTangent (uniform test)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
open ColdStartV13.V0808GainB2Pointwise (Certificate)
open ColdStartV13.V0808GainB2SelectedAv (oldLikelihood)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open ColdStartV13.V0808GainUniformPhysicalTangent (test_mass)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockSurvivalTablePrice (survivalMeasure)
open ColdStartV13.RelativeDeBruijn
open InformationTheory
open scoped ContDiff ENNReal
noncomputable section
variable {d n h : ℕ}
local notation "X" => Space d
local notation "A" n:max => ArraySpace n d
local notation "S" n:max => State d n

def fixedMultiplier (E : S n≃S n) (R : A n→L[ℝ]A n) (a : A n)
    (v : Fin n→ℝ) (x : X) : X→L[ℝ]A n :=
  R.comp (physicalW E a v x)

theorem fixedMultiplier_smooth (E : S n≃S n) (hE : ContDiff ℝ 3 E)
    (hI : ContDiff ℝ 3 E.symm) (R : A n→L[ℝ]A n) (a : A n) (v : Fin n→ℝ) :
    ContDiff ℝ 2 (fixedMultiplier E R a v) := by
  let extract : (S n→L[ℝ]S n)→L[ℝ](A n→L[ℝ]A n) :=
    ((ContinuousLinearMap.compL ℝ (A n) (S n) (A n)) (ContinuousLinearMap.snd ℝ X (A n))).comp
      ((ContinuousLinearMap.compL ℝ (A n) (S n) (S n)).flip (ContinuousLinearMap.inr ℝ X (A n)))
  let Q : (A n→L[ℝ]A n)→L[ℝ](X→L[ℝ]A n) :=
    ((ContinuousLinearMap.compL ℝ X (A n) (A n)) R).comp
      ((ContinuousLinearMap.compL ℝ X (A n) (A n)).flip (lift v))
  have hEa : ContDiff ℝ 2 (fderiv ℝ E) := hE.fderiv_right (by norm_num)
  have hIa : ContDiff ℝ 2 (fun x : X=>E.symm (x,a)) :=
    (hI.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have hArray : ContDiff ℝ 2 (fun x=>dArray E (E.symm (x,a))) :=
    extract.contDiff.comp (hEa.comp hIa)
  change ContDiff ℝ 2 (fun x=>Q (dArray E (E.symm (x,a))-ContinuousLinearMap.id ℝ (A n)))
  exact Q.contDiff.comp (hArray.sub contDiff_const)

/-- The normalized observed side mark is multiplied by exactly the
same physical spare as the B2 window, not an unrelated scale. -/
theorem spare_eq (D : Data d) (H : D.H=h+1) (ζ : Reduction D.p D.H)
    (θ : Icc (0:ℝ) 1) {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let ζθ := uniform ζ θ
    let b := column (H ▸ ζθ : Reduction D.p (h+1)) s p
    precisionGain p*b (Fin.last (physicalCount D.p h + size D.p h))=spare D ζθ s p :=
  compact_spare D.p1 _ H hs hp

/-- The exact high quadratic cost, at the same native fixed-side mark,
is the unaugmented static curvature plus the actual paid B2 term. -/
theorem actual (D : Data d) (H : D.H=h+1)
    (E : S (M D.p h)≃S (M D.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (ζ : Reduction D.p D.H) (θ : Icc (0:ℝ) 1) (k : ℝ→Joint X→ℝ)
    (τ s p : ℝ) (y : S (M D.p h)) (κ : Kernel X X) [IsMarkovKernel κ]
    (A₀ J : X→ℝ) (hJ : ContDiff ℝ 2 J) (hPSD : ∀x z,0≤fderiv ℝ (fderiv ℝ J) x z z)
    (β : ℝ) (o : X)
    (hL : DifferentiableAt ℝ (Function.uncurry (relativeJointLog κ A₀ β)) (y.1,o))
    (hMark : let ζθ := uniform ζ θ
      let b := column (H ▸ ζθ : Reduction D.p (h+1)) s p
      momScore (Function.uncurry (relativeJointLog κ A₀ β)) (y.1,o) =
        spare D ζθ s p • observedMark (k p) p b E y) :
    let ζθ := uniform ζ θ
    let b := column (H ▸ ζθ : Reduction D.p (h+1)) s p
    let v := test (H ▸ ζ : Reduction D.p (h+1)) s
    let j : Fin (M D.p h) := Fin.last (physicalCount D.p h+size D.p h)
    let R := (scale (d:=d) (physicalRadius D.q) (fun i=>(bounds D.frame i).1.ne')).toContinuousLinearMap
    let W := fixedMultiplier E R (fixedArray j y) v
    let z := spare D ζθ s p • observedMark (k p) p b E y
    ENNReal.ofReal (τ^2*‖weightedScore (κ y.1) (hNRoot J hJ (intoN W) y.1) β o‖^2) =
      ENNReal.ofReal (τ^2*‖hessianRoot J hJ y.1 z‖^2)+window D H E ζ θ k τ s p y := by
  intro ζθ b v j R W z
  have hW : DifferentiableAt ℝ W y.1 :=
    (fixedMultiplier_smooth E hE hI R (fixedArray j y) v).differentiable (by norm_num) _
  rw [←weighted_momScore_eq κ A₀ β (hNRoot J hJ (intoN W)) (y.1,o) hL]
  change momScore (Function.uncurry (relativeJointLog κ A₀ β)) (y.1,o)=z at hMark
  rw [hMark,tested_budget J hJ hPSD W y.1 z hW,mul_add,
    ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (hs_nonneg _ _))]
  rfl

/-- The native Ω theorem bills the chronological price polynomial.
This is already part of the stock P coefficient used in both gain
square prices and in the leading sampled-length coefficient A. -/
theorem survival_coefficient (D : Data d) (step : ℕ) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) (Ipos : ℝ≥0∞) :
    ENNReal.ofReal (D.q⁻¹^100*D.a)*VisitCoefficientOmegaPrice.bill D step Λ ν Ipos ≤
      V0808GainSquareBills.P D*ENNReal.ofReal D.a*V0808GainAvTail.bill D step Λ ν Ipos := by
  let q := D.q⁻¹
  let T := V0808GainAvTail.bill D step Λ ν Ipos
  have hq : 0≤q := (inv_pos.mpr D.frame.q_pos).le
  change ENNReal.ofReal (q^100*D.a)*(Data.pricePolynomial q*T)≤_
  calc
    _ = (ENNReal.ofReal (q^100)*Data.pricePolynomial q)*ENNReal.ofReal D.a*T := by
      rw [ENNReal.ofReal_mul (pow_nonneg hq _)]
      ring
    _ ≤ _ := mul_le_mul' (mul_le_mul' (self_le_add_right _ _) le_rfl) le_rfl

/-- Same fixed-side native B2 square on original Ω. Its Av result is
already supplied by the existing scheduled window theorem. -/
theorem scheduled_survival (D : Data d) (H : D.H=h+1)
    (E : S (M D.p h)≃S (M D.p h)) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y : S (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    (hMove : ∀y z,E (y+VisitNativeTraceRead.atom (Fin.last (physicalCount D.p h+size D.p h)) z)=
      E y+VisitNativeTraceRead.atom (Fin.last (physicalCount D.p h+size D.p h)) z)
    (depth : ℕ) {ξ : ℝ} (hξ : 0<ξ) (history : ℕ→ℝ×ℝ) (step : ℕ)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (ν : Measure X) [IsProbabilityMeasure ν] (Ipos : ℝ≥0∞)
    (ζ : Reduction D.p D.H) (θ : Icc (0:ℝ) 1) :
    let Λ := phaseLaw D.frame depth ξ history (step+1)
    letI : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ history (step+1)).1
    let k := oldLikelihood D depth ξ history step
    klDiv Λ (ν.prod (stdGaussian X))≠⊤ →
    let ζθ := uniform ζ θ
    (∫⁻ s,∫⁻ p,∫⁻ y,window D H E ζ θ k τ s (max 10 p) y
      ∂observed Λ ζθ s (max 10 p) H E ∂bracketMeasure D.L ∂survivalMeasure d step)≤
      V0808GainSquareBills.P D*ENNReal.ofReal D.a*V0808GainAvTail.bill D step Λ ν Ipos := by
  intro Λ k hKL ζθ
  let : IsProbabilityMeasure Λ := (phaseLaw_hasMoment D.frame depth ξ history (step+1)).1
  let ζ₀ : Reduction D.p (h+1) := H ▸ ζ
  have hv (s : ℝ) (hS : s∈Icc (0:ℝ) (1/16)) (p : ℝ) (_hp : 10≤p) :
      (∑j,(test ζ₀ s j)^2)≤4 :=
    (test_mass D.p1 ζ₀ s).trans ((pow_le_pow_left₀ hS.1 hS.2 2).trans (by norm_num))
  have hK : ∀ p≥10, ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) ∧
      (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p) :=
    (V0808CanonicalOldLikelihood.actual D.frame depth hξ history step).2
  simp_rw [V0808GainNativeWindowB2Charge.window_eq D H E hE hI hMove ζ θ k]
  refine le_trans ?_ (survival_coefficient D step Λ ν Ipos)
  exact V0808GainB2SelectedOmega.survival std D H E hE hI hPos hB2 step ht hτ u Λ ν hKL Ipos ζθ k
    (fun p hp=>(hK p hp).1) (fun p hp=>(hK p hp).2.1) (fun p hp=>(hK p hp).2.2)
    (fun s _=>test ζ₀ s) hv

end
end ColdStartV13.V0808GainNativeHighCostSplit

#assert_standard_axioms ColdStartV13.V0808GainNativeHighCostSplit.actual
#assert_standard_axioms ColdStartV13.V0808GainNativeHighCostSplit.spare_eq
#print axioms ColdStartV13.V0808GainNativeHighCostSplit.actual
#print axioms ColdStartV13.V0808GainNativeHighCostSplit.spare_eq

#assert_standard_axioms ColdStartV13.V0808GainNativeHighCostSplit.survival_coefficient
#assert_standard_axioms ColdStartV13.V0808GainNativeHighCostSplit.scheduled_survival
#print axioms ColdStartV13.V0808GainNativeHighCostSplit.scheduled_survival
