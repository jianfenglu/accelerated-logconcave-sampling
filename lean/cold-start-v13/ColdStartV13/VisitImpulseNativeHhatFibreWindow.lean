import ColdStartV13.VisitTerminalPhysicalPointwise

namespace ColdStartV13.VisitImpulseNativeHhatFibreWindow
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientLocalBarePoint ColdStartV13.VisitCoefficientLocalBareRetained
open ColdStartV13.VisitCoefficientLocalNativePrice ColdStartV13.VisitCoefficientLocalEndpoint
open ColdStartV13.VisitCoefficientNativeChartData ColdStartV13.VisitTerminalPhysicalPath
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitTerminalCorrectedRow ColdStartV13.VisitCoefficientTableSelection
open ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitTerminalResidual
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitTerminalCrudeBill
open ColdStartV13.VisitTerminalPhysicalBudget ColdStartV13.VisitTerminalOriginIdentification
open ColdStartV13.VisitTerminalPhysicalPointwise ColdStartV13.VisitPrecisionAverage
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

/-- The original physical unit-window inequality before integrating the
phase entropy. In particular it supplies a measurable conditional KL
majorant for the mixed Φ⁰ lag/velocity test, without a uniform fibre
entropy assumption or a new measurable energy hypothesis. -/
theorem energy (C : Data d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X × X)) [IsProbabilityMeasure Λ] (x : X)
    (hKL : klDiv (Λ.condKernel x) (stdGaussian X) ≠ ⊤)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H)
    {s p₀ : ℝ} (hs : s ∈ Ioc (0 : ℝ) (1/16)) (hp : 10 ≤ p₀)
    (hmax : p₀ ≤ endPoint C.L+6) (term : Bool) (f : Field) :
    VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 1 s x p₀ ≤
      2*VisitCoefficientLocalEndpoint.energy C u i a term f Λ ζ 0 s x p₀+
      4*localCap C f*klDiv (Λ.condKernel x) (stdGaussian X) := by
  let μ := Λ.condKernel x
  let j := nodeSlot C i a
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let B := retainedBare C u i a term f x
  let N := retainedRow (chart C.frame r x i.val l j) (localP (d:=d) j) (mtx C u i a term f)
  let hs' : s ∈ Icc (0 : ℝ) (1/16) := ⟨hs.1.le,hs.2⟩
  have hB := (VisitTerminalLocalNative.controlled C ht u μ x i a ζ ⟨0,by simp⟩ hs hp term f).1
  have hN k : ContDiff ℝ 2 (N k) := VisitTerminalCorrectedRow.smooth _
    ((VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ (gain p₀) s 0).1.of_le
      (by simp)) _ _ (regular C u i a term f) k
  have H := VisitTerminalPhysicalBudget.local_price C ht u μ hKL x ζ j hs' hp hmax B N hB hN
    (fun k y=>VisitTerminalCorrectedRow.local_support j _ _ k y) (localCap C f) (finiteL C f) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with p hpp
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      let θ' : Icc (0 : ℝ) 1 := ⟨θ,hθ.1.le,hθ.2⟩
      have hθ' : localChart ζ j θ=atReduction ζ j θ' := by
        unfold localChart
        congr 1
        apply Subtype.ext
        exact clip_eq θ'.property
      rw [hθ']
      have H := (VisitTerminalLocalNative.controlled C ht u μ x i a ζ θ' hs
        (hp.trans hpp.1) term f).2
      exact increase _ _ _ _ _ _ H (test C ht u _ _ _ _ _
        (local_le C f (hp.trans hpp.1) (by linarith only [hmax,hpp.2]) hs')))
  have hi := local_at C u Λ x i a ζ ⟨1,by simp⟩ hs' hp term f
  simp only [stop_eq] at hi
  have hz := local_zero C ht u Λ x i a ζ hs' hp term f
  simpa only [μ, j, l, r, B, N, hi, hz] using H

end
end ColdStartV13.VisitImpulseNativeHhatFibreWindow
#print axioms ColdStartV13.VisitImpulseNativeHhatFibreWindow.energy
