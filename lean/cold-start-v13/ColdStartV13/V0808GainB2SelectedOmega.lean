import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainB2Pointwise
import ColdStartV13.V0808GainB2IntegratedGeometry

/-! Lift the ordinary selected chart's exact B2 certificate through
the original fixed-length observed law. The old normalized read is
the sealed at_keep witness; neither phase nor chart is substituted. -/
namespace ColdStartV13.V0808GainB2SelectedOmega
open Set Filter MeasureTheory InformationTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitObservedPhaseWhite
open ColdStartV13.RelativeDeBruijn
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (observed take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitStackAuxiliaryFixedLengthHstarPayoff (readMark markRow)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitNativeChronologicalBridge (dArray)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.V0808GainB2WholeTable.Radius (physicalRadius bounds)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitCoefficientWeightedTable (weighted billRows)
open ColdStartV13.VisitCoefficientOmegaPrice (bill)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.V0808GainB2Pointwise (Certificate)
open ColdStartV13.V0808GainB2IntegratedGeometry (cost spare spare_sq_le measurable_cost tangent tangent_eq)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" => State d

theorem exact_sample {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    (D : Data d) (H : D.H=h+1) (E : S (M D.p h)≃S (M D.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y : S (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction D.p D.H)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    (hLaw : (momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (v : Fin (M D.p h)→ℝ) (hv : ∑i,(v i)^2≤4) :
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun k=>(bounds D.frame k).1.ne'
    let R := (scale (d:=d) sr hs).toContinuousLinearMap
    let C := cost basis E R v (column (H ▸ ζ : Reduction D.p (h+1)) s p) k τ (spare D ζ s p) p
    Measurable C ∧
      (∀ᵐ x ∂Λ.fst,∀ y : ArraySpace (Total D.p D.H+1) d,
        C (E (take H (x,y))) ≤ ENNReal.ofReal (D.q⁻¹^100*D.a)*
          weighted t (fun j=>markRow D t u (Λ.condKernel x) x ζ s p j y)) := by
  intro sr hs' R C
  have hc : ContDiff ℝ 2 E := hE.of_le (by norm_num)
  have hi : ContDiff ℝ 1 E.symm := hI.of_le (by norm_num)
  refine ⟨measurable_cost basis E hc hi R _ _ k hk hkP _ _ _,?_⟩
  have hRead := VisitStackAuxiliaryFixedLengthNativeMark.at_keep Λ D.p1 ζ H hs hp E k hk hkP hLaw
  filter_upwards [hRead] with x hx
  intro y
  let z := readMark D (Λ.condKernel x) ζ s p y
  let y₀ := E (take H (x,y))
  have hz : observedMark k p (column (H ▸ ζ : Reduction D.p (h+1)) s p) E y₀=z := hx y
  have hy₀ : y₀.1=x := hPos (take H (x,y))
  let Q := fun a : X=>R (dArray E (E.symm (a,y₀.2)) (lift v z)-lift v z)
  have hMain := hB2 ht u x z y v hv basis
  change ENNReal.ofReal (hsSq basis (fderiv ℝ Q x))≤_ at hMain
  have hScale : τ^2*spare D ζ s p ^ 2≤1 :=
    (mul_le_mul_of_nonneg_left (spare_sq_le D ζ s hp) (sq_nonneg τ)).trans (by simpa only [mul_one] using hτ)
  have hSq : 0≤hsSq basis (fderiv ℝ Q x) := Finset.sum_nonneg (fun i _=>sq_nonneg _)
  change ENNReal.ofReal (τ^2*spare D ζ s p ^ 2*
    hsSq basis (tangent E R v y₀ (observedMark k p (column (H ▸ ζ : Reduction D.p (h+1)) s p) E y₀)))≤_
  rw [hz,tangent_eq E hc hi,hy₀]
  exact (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left hSq hScale)).trans hMain

/-- Same actual selected E for the mark, compact observation and all
native retained rows under the original survival/bracket law. -/
theorem survival {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X)
    (D : Data d) (H : D.H=h+1) (E : S (M D.p h)≃S (M D.p h))
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y : S (M D.p h),(E y).1=y.1) (hB2 : Certificate D H E)
    (step : ℕ) {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (u : D.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (Ipos : ℝ≥0∞) (ζ : Reduction D.p D.H)
    (k : ℝ→Joint X→ℝ) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p))
    (hkP : ∀p,10≤p→∀ z,0<k p z)
    (hLaw : ∀p,10≤p→(momentumObservedLaw Λ (precisionGain p) (√(1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p))
    (v : ℝ→ℝ→Fin (M D.p h)→ℝ)
    (hv : ∀s∈Icc (0:ℝ) (1/16),∀p,10≤p→∑i,(v s p i)^2≤4) :
    let sr : Fin (M D.p h)→ℝ := physicalRadius D.q
    let hs := fun k=>(bounds D.frame k).1.ne'
    let R := (scale (d:=d) sr hs).toContinuousLinearMap
    let C := fun s p=>cost basis E R (v s p) (column (H ▸ ζ : Reduction D.p (h+1)) s p)
      (k p) τ (spare D ζ s p) p
    (∫⁻ s,∫⁻ p,∫⁻ y,C s (max 10 p) y ∂observed Λ ζ s (max 10 p) H E
      ∂bracketMeasure D.L ∂ClockSurvivalTablePrice.survivalMeasure d step)≤
        ENNReal.ofReal (D.q⁻¹^100*D.a)*bill D step Λ ν Ipos := by
  intro sr hs R C
  apply VisitStackAuxiliaryFixedLengthOmegaW.actual D H step ht u Λ ν hKL Ipos ζ E
    hE.continuous.measurable (ENNReal.ofReal (D.q⁻¹^100*D.a)) ENNReal.ofReal_ne_top C
  · intro s hS p hP
    exact (exact_sample basis D H E hE hI hPos hB2 ht hτ u Λ ζ hS hP
      (k p) (hk p hP) (hkP p hP) (hLaw p hP) (v s p) (hv s hS p hP)).1
  · intro s hS p hP
    exact (exact_sample basis D H E hE hI hPos hB2 ht hτ u Λ ζ hS hP
      (k p) (hk p hP) (hkP p hP) (hLaw p hP) (v s p) (hv s hS p hP)).2

end
end ColdStartV13.V0808GainB2SelectedOmega
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedOmega.exact_sample
#assert_standard_axioms ColdStartV13.V0808GainB2SelectedOmega.survival
#print axioms ColdStartV13.V0808GainB2SelectedOmega.survival
