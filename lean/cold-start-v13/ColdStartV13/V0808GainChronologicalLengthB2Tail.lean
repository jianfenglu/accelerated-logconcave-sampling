import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalLengthB2
import ColdStartV13.V0808GainB2TailTable
import ColdStartV13.V0808GainAllRowB2Prices
import ColdStartV13.V0808GainStockScoreChronological
import ColdStartV13.V0808GainMaximumReadback

/-! The clocked high B2 square on the two terminal precision windows.
Use the same exact selected Book and its numerically paid source table.
There is no pointwise entropy assertion for this derivative square. -/
namespace ColdStartV13.V0808GainChronologicalLengthB2Tail
open Set MeasureTheory ProbabilityTheory InformationTheory
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom)
open VisitActualMatrixAdjoint (std)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitJointPhaseWhite (Joint)
open VisitCoefficientWeightedTable (billRows)
open VisitPrecisionAverage (endPoint)
open V0808GainB2IntegratedGeometry (cost spare)
open V0808GainB2Pointwise (Certificate)
open V0808GainNativeWindowB2Charge (eq_cost)
open V0808GainChronologicalLengthB2 (high)
open V0808GainChronologicalSideFrames (radial testedVector)
open V0808GainAllChartBook (Material height)
open V0808GainStockScoreChronological (Admissible)
open V0808GainMaximumReadback (Path t₀)
open scoped ENNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) h)
local notation "N" C:max => physicalCount (Data.p C) h+size (Data.p C) h

theorem at_precision (C : Data d) (H : C.H=h+1) (E : S C≃S C)
    (hE : ContDiff ℝ 3 E) (hEi : ContDiff ℝ 3 E.symm)
    (hPos : ∀y,(E y).1=y.1) (hCert : Certificate C H E)
    (hShift : ∀y z,E (y+atom (Fin.last (N C)) z)=E y+atom (Fin.last (N C)) z)
    {t τ : ℝ} (ht : t∈Icc 0 (1/2)) (hτ : τ^2≤1) (cl : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (a : ℝ→Fin (Total C.p (h+1))→ℝ)
    (k : ℝ→Joint X→ℝ) (hk : Admissible Λ k)
    {s p : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p)
    (hm : ∑j,(testedVector C (a s) j)^2≤4) :
    (∫⁻y,high C H E ζ a k τ s p y ∂observed Λ ζ s p H E)≤
      ENNReal.ofReal (C.q⁻¹^100*C.a)*
        (∫⁻x,billRows C t cl (Λ.condKernel x) x ζ s p ∂Λ.fst) := by
  obtain ⟨hK,hP,hLaw⟩ := hk p hp
  let R := (radial (h:=h) C).toContinuousLinearMap
  let v := testedVector C (a s)
  let b := column (H ▸ ζ : Reduction C.p (h+1)) s p
  let F := cost std E R v b (k p) τ (spare C ζ s p) p
  have hEq (y : S C) : high C H E ζ a k τ s p y=F y :=
    eq_cost E hE hEi _ hShift R v b (k p) τ _ p y
  simp_rw [hEq]
  obtain ⟨hM,hPoint⟩ := V0808GainB2SelectedOmega.exact_sample std C H E hE hEi hPos hCert
    ht hτ cl Λ ζ hs hp (k p) hK hP hLaw v hm
  exact VisitStackAuxiliaryFixedLengthOmegaW.at_length C H ht cl Λ ζ hs hp E
    hE.continuous.measurable (ENNReal.ofReal (C.q⁻¹^100*C.a)) ENNReal.ofReal_ne_top F hM hPoint

theorem actual (C : Data d) (p : Path C)
    (E : State d (M C.p (C.H-1))≃State d (M C.p (C.H-1)))
    (c : Fin (M C.p (C.H-1))→ℝ) (hMat : Material C p.start p.clock p.row E c)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hPos : ∀y,(E y).1=y.1)
    (hShift : ∀y z,E (y+atom (Fin.last (physicalCount C.p (C.H-1)+size C.p (C.H-1))) z)=
      E y+atom (Fin.last (physicalCount C.p (C.H-1)+size C.p (C.H-1))) z)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ν : Measure X) [IsProbabilityMeasure ν] (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤)
    (ζ : Reduction C.p C.H) (a : ℝ→Fin (Total C.p ((C.H-1)+1))→ℝ)
    (k : ℝ→Joint X→ℝ) (hk : Admissible Λ k)
    {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hm : ∑j,(testedVector C (a s) j)^2≤4) :
    let P := endPoint C.L
    (∫⁻v in Ioc P (P+2),∫⁻y,high C (height C) E ζ a k (t₀ C p) s (max 10 v) y
      ∂observed Λ ζ s (max 10 v) (height C) E)≤
      2*(ENNReal.ofReal (C.q⁻¹^100*C.a)*Data.excess Λ ν) := by
  intro P
  let B := ENNReal.ofReal (C.q⁻¹^100*C.a)
  let J := fun v : ℝ=>∫⁻x,billRows C p.start p.clock (Λ.condKernel x) x ζ s (max 10 v) ∂Λ.fst
  have hJ : (∫⁻v in Ioc P (P+2),J v)≤2*Data.excess Λ ν :=
    V0808GainB2TailTable.endpoint C p.start.property p.clock Λ ν hKL ζ hs
  have hCert : V0808GainB2Pointwise.Certificate C (height C) E :=
    V0808GainAllRowB2Prices.certificate C p.start p.clock p.row E c hMat hPos
  have hT : t₀ C p∈Icc (0:ℝ) (1/2) := V0808GainSquareBills.τ_mem C p.start.property p.row
  have hτ : (t₀ C p)^2≤1 := (pow_le_pow_left₀ hT.1 hT.2 2).trans (by norm_num)
  calc
    _≤∫⁻v in Ioc P (P+2),B*J v := by
      apply lintegral_mono
      intro v
      exact at_precision C (height C) E hE hI hPos hCert hShift p.start.property hτ
        p.clock Λ ζ a k hk hs (le_max_left _ _) hm
    _=B*(∫⁻v in Ioc P (P+2),J v) := lintegral_const_mul' B J ENNReal.ofReal_ne_top
    _≤B*(2*Data.excess Λ ν) := mul_le_mul' le_rfl hJ
    _=_ := mul_left_comm B 2 (Data.excess Λ ν)

end
end ColdStartV13.V0808GainChronologicalLengthB2Tail
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthB2Tail.at_precision
#assert_standard_axioms ColdStartV13.V0808GainChronologicalLengthB2Tail.actual
