import ColdStartV13.VisitTerminalSelectedTable
namespace ColdStartV13.VisitTerminalSourceTable
open ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def rowCost (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X)
    (x : X) (ζ : Reduction C.p C.H) (s p : ℝ) (j : C.Idx) : ℝ≥0∞ :=
  let v := direction C.p C.H ζ
  let b := amplitude (normFactor C.p C.H ζ) s
  let w := (C.w t u j).d
  ∫⁻ y,rowPrice μ v b p C.U C.a w x (C.obs t u j x) y
    ∂(sourceRetainedJoint μ (axis (gain p) (full (gain p) (retained C.p C.H ζ s))) (gain p)).fst

theorem row_window (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (ζ : Reduction C.p C.H) (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16)) (j : C.Idx)
    {p₀ : ℝ} (hp : 10≤p₀) :
    (∫⁻ p in Icc p₀ (p₀+1),rowCost C t u μ x ζ s p j) ≤
      ENNReal.ofReal (5*C.a*(p₀+2)+40*C.a*(p₀+2)^3)*klDiv μ (stdGaussian X) := by
  let v := direction C.p C.H ζ
  let b := amplitude (normFactor C.p C.H ζ) s
  let w := (C.w t u j).d
  let A' := C.obs t u j x
  have hA (k : Fin (C.w t u j).size) : Measurable (fun y=>A' y k) :=
    (render_continuous C.frame (reads C.p C.H d) C.p1 _).measurable.comp (measurable_const.prodMk measurable_id)
  have hw := whole_window μ v (normalized_unit C.p1 _ ζ) (amplitude_bound (norm_sq_bounds C.p1 C.H ζ).2 s)
    C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode w (C.gain ht u j) x A' hA hp hKL
  refine Eq.trans_le (lintegral_congr_ae ?_) hw
  filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hx
  dsimp only [rowCost,v,b,A']
  rw [physical_vector C.p1 ζ hs (hp.trans hx.1)]

/-- Before integrating the native retained side x: sum of the genuine row
expectations over the unit precision window. The nonuniform entropy of this
single source fibre is retained with coefficient one. -/
theorem source_window (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (ζ : Reduction C.p C.H) (s : ℝ) (hs : s∈Icc (0:ℝ) (1/16))
    {p₀ : ℝ} (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6) :
    (∑j : C.Idx,∫⁻ p in Icc p₀ (p₀+1),rowCost C t u μ x ζ s p j) ≤ klDiv μ (stdGaussian X) := by
  let k := 5*C.a*(p₀+2)+40*C.a*(p₀+2)^3
  let G := klDiv μ (stdGaussian X)
  have hper (j : C.Idx) := row_window C ht u μ hKL x ζ s hs j hp
  have htot := (card_scale C hp hmax).trans (absorption C)
  calc
    _ ≤ ∑ _ : C.Idx, ENNReal.ofReal k*G := sum_le_sum (fun j _=>hper j)
    _ = ENNReal.ofReal ((Fintype.card C.Idx:ℝ)*k)*G := by
      simp only [sum_const,card_univ,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity : 0≤(Fintype.card C.Idx:ℝ)),
        ENNReal.ofReal_natCast,mul_assoc]
    _ ≤ ENNReal.ofReal 1*G := mul_le_mul_left (ENNReal.ofReal_le_ofReal htot) _
    _ = _ := by simp [G]
end
end ColdStartV13.VisitTerminalSourceTable
#print axioms ColdStartV13.VisitTerminalSourceTable.source_window
