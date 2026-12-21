import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainAllChartBook
import ColdStartV13.V0808GainChronologicalCurvature
import ColdStartV13.V0808GainNativeSplitOrigin
import ColdStartV13.V0808StarCompactGainInputs
import ColdStartV13.V0106PrefixReceiver

/-! Geometric data for the actual chronological chart, independent of paid rates. -/
namespace ColdStartV13.V0808GainChronologicalRatePaid
open Set MeasureTheory ContinuousLinearMap
open VisitArrayConditioning VisitNativeAncestralDensity
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitStackAuxiliaryFullLabels (M size)
open VisitActualTraceSlots (physicalCount)
open VisitNativeTraceRead (atom peek)
open VisitStackAuxiliaryFixedLengthObservedLaw (take)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open VisitCoefficientSplitArray (keep)
open VisitCoefficientWeightedTable (weighted)
open VisitActualPathHessianPrice (pathRadius pathRead)
open V0808GainMaximumReadback (Path)
open V0808GainChronologicalCurvature (scalePath)
open V0808GainAllChartBook (height Material)
open V0808UniformGainColumn (scaledReduction)
open V0808StarCompactGainInputs (allowed)
open V0106PrefixReceiver (n)
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "S" C:max => State d (M (Data.p C) (Data.H C-1))
local notation "Y" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d
local notation "sp" C:max => Fin.last (physicalCount (Data.p C) (Data.H C-1)+size (Data.p C) (Data.H C-1))

structure Geometry (C : Data d) (r : Path C) (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ) : Prop where
  mat : Material C r.start r.clock r.row E c
  smooth : ContDiff ℝ 3 E
  inverse : ContDiff ℝ 3 E.symm
  pos : ∀y,(E y).1=y.1
  spare : ∀y,peek (sp C) (E y)=peek (sp C) y
  shift : ∀y z,E (y+atom (sp C) z)=E y+atom (sp C) z
  coef : c (sp C)=0
  radius : (pathRadius (C.w r.start r.clock r.row).d)^2=1-∑i,(c i)^2
  radPos : 0<pathRadius (C.w r.start r.clock r.row).d
  radBound : pathRadius (C.w r.start r.clock r.row).d≤1
  cent : ∀x y,(E (take (height C) (x,y))).1+(lift (d:=d) c).adjoint (E (take (height C) (x,y))).2=
    pathRead x (C.w r.start r.clock r.row).d (C.obs r.start r.clock r.row x) (keep y)
  displ : ∀ (x z : X) (y : Y C) (b : Fin (M C.p (n C))→ℝ),
    (∑i,(b i)^2)≤4 →
    ENNReal.ofReal (‖displacement E b (take (height C) (x,y)) z‖^2)≤
      ENNReal.ofReal (C.q⁻¹^100*C.a)*
        weighted r.start (fun i=>ENNReal.ofReal
          (VisitCoefficientRetainedRows.row C r.start r.clock x i y z))

theorem select (C : Data d) (r : Path C) :
    ∃ (E : S C≃S C) (c : Fin (M C.p (n C))→ℝ), Geometry C r E c := by
  obtain ⟨E,c,hMat,hE,hI,hX,hSp,hShift,hc,hRad,hr,hr₁,hCtr,hDis⟩ :=
    V0808GainAllChartBook.actual C r.start.property r.clock r.row
  exact ⟨E,c,hMat,hE,hI,hX,hSp,hShift,hc,hRad,hr,hr₁,hCtr,hDis⟩

theorem read_spare (C : Data d) (r : Path C) {E : S C≃S C} {c : Fin (M C.p (n C))→ℝ}
    (g : Geometry C r E c) (z : X) : (lift (d:=d) c).adjoint (atom (sp C) z).2=0 := by
  rw [V0808GainNativeSplitOrigin.Split.read_atom c _ _,g.coef,zero_smul]

theorem geometry_cast_scale {p h h' : ℕ} (H : h=h') (ζ : Reduction p h) (θ : Icc (0:ℝ) 1) :
    (H ▸ scaledReduction ζ θ : Reduction p h')=scaledReduction (H ▸ ζ : Reduction p h') θ := by
  cases H
  rfl

theorem geometry_uniform_at (C : Data d) (r : Path C) (θ : ℝ) :
    scalePath C r θ={r with red:=scaledReduction r.red (allowed θ)} := by
  let θ₀ : Icc (0:ℝ) 1 := ⟨max 0 (min θ 1),
    le_max_left _ _,max_le (by norm_num) (min_le_right _ _)⟩
  have hθ : θ₀=allowed θ := Subtype.ext (by
    change max 0 (min θ 1)=max 0 (min 1 θ)
    rw [min_comm θ (1:ℝ)])
  change {r with red:=V0808GainUniformPhysicalTangent.uniform r.red θ₀}=
    {r with red:=scaledReduction r.red (allowed θ)}
  exact congrArg (fun z : Icc (0:ℝ) 1=>
    {r with red:=V0808GainUniformPhysicalTangent.uniform r.red z}) hθ

/-- Controller-independent leading cap for absolute θ-product L¹.
The sharper M bound is retained for the signed leading term. -/
def uniformCurvatureCap (C : Data d) (Λ : Measure (X×X)) (ν : Measure X) : ℝ :=
  (ENNReal.ofReal (5*C.a*VisitCoefficientPrecisionCeiling.cap C)*Data.excess Λ ν).toReal

end
end ColdStartV13.V0808GainChronologicalRatePaid
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.select
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.read_spare
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.geometry_cast_scale
#assert_standard_axioms ColdStartV13.V0808GainChronologicalRatePaid.geometry_uniform_at
