import ColdStartV13.VisitTerminalPhysicalBudget
import ColdStartV13.VisitCoefficientInitialMaterial
namespace ColdStartV13.VisitTerminalCorrectedRow
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSplitArray
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientScheduledMaterial ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitTerminalResidual ColdStartV13.VisitTerminalCharts
open ColdStartV13.VisitCoefficientQuietDirections ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.VisitCoefficientInitialMaterial ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ImplicitRowBlockLift
noncomputable section
variable {m d : ℕ} {I : Type} [Fintype I] [DecidableEq I]
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Z" => ArraySpace (m+1) d
local notation "W" => V I

def retainedRow (T : Z→W) (P : Z→L[ℝ]W) (F : W→W→L[ℝ]W) (i : I) : Y→Y :=
  Nrow (fun y=>T (ins y)) (P.comp ins) F i

theorem lifted (T : Z→W) (hT : ∀y,T (ins (keep y))=T y) (P : Z→L[ℝ]W)
    (hP : (P.comp ins).comp keep=P) (F : W→W→L[ℝ]W) (i : I) :
    row (retainedRow T P F i)=Nrow T P F i := by
  have hk : (keep (m:=m) (d:=d)).adjoint=ins := by rw [←ins_adj,ContinuousLinearMap.adjoint_adjoint]
  have hpa : ins.comp (P.comp ins).adjoint=P.adjoint := by
    conv_rhs=> rw [←hP,ContinuousLinearMap.adjoint_comp,hk]
  funext y
  change ins ((P.comp ins).adjoint ((F (T (ins (keep y)))).adjoint (basisDir i))) =
    P.adjoint ((F (T y)).adjoint (basisDir i))
  rw [hT]
  exact congrArg (fun A : W→L[ℝ]Z=>A ((F (T y)).adjoint (basisDir i))) hpa

theorem smooth (T : Z→W) (hT : ContDiff ℝ 2 T) (P : Z→L[ℝ]W)
    (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F) (i : I) :
    ContDiff ℝ 2 (retainedRow T P F i) :=
  (rowMap (P.comp ins) i).contDiff.comp (hF.comp (hT.comp ins.contDiff))

theorem material_eq (μ : Measure X) (β : ℝ) (e h : Fin (m+1)→ℝ) (T : Z→W)
    (hT : ∀y,T (ins (keep y))=T y) (P : Z→L[ℝ]W) (hP : (P.comp ins).comp keep=P)
    (B : I→Y→ℝ) (F : W→W→L[ℝ]W) (i : I) (y : Z) :
    VisitTerminalOneCoefficient.material μ β e h (B i) (retainedRow T P F i) y =
      VisitCoefficientScheduledMaterial.material μ β e h (fun i z=>B i (keep z)) T P F i y := by
  unfold VisitTerminalOneCoefficient.material VisitCoefficientScheduledMaterial.material motion
  rw [lifted T hT P hP F i]

theorem read_ins_keep (j : Fin m) (y : Z) :
    readBlock j.castSucc (ins (keep y))=readBlock j.castSucc y := by
  ext i
  simp only [readBlock_apply,ins_read,keep_read]

theorem local_factor {p H : ℕ} (j : Fin (size p H)) :
    ((localP (d:=d) j).comp ins).comp keep=localP j := by
  ext1 y
  simp only [ContinuousLinearMap.comp_apply,localP,add_apply,read_ins_keep]

theorem initial_factor (p H : ℕ) :
    ((initialP p H d).comp ins).comp keep=initialP p H d := by
  ext1 y
  simp only [ContinuousLinearMap.comp_apply,initialP,read_ins_keep]

theorem local_chart (C : Data d) (r : ℝ) (x : X) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (y : ArraySpace (Total C.p C.H+1) d) :
    chart C.frame r x i l j (ins (keep y))=chart C.frame r x i l j y := by
  have hP := congrArg (fun P=>P y) (local_factor (d:=d) j)
  simp only [chart,VisitCoefficientFreshPhysicalCenter.center,VisitTerminalResidual.keep_ins]
  rw [show localP j (ins (keep y))=localP j y from hP]

theorem initial_chart (p H : ℕ) (x : X) (y : ArraySpace (Total p H+1) d) :
    initialT p H d x (ins (keep y))=initialT p H d x y := by
  exact congrArg (fun q=>includeBlock false x+q) (congrArg (fun P=>P y) (initial_factor (d:=d) p H))

theorem local_support {p H : ℕ} (j : Fin (size p H)) (T : ArraySpace (Total p H+1) d→V (Option Bool×Fin d))
    (F : V (Option Bool×Fin d)→V (Option Bool×Fin d)→L[ℝ]V (Option Bool×Fin d))
    (k : Option Bool×Fin d) (y : ArraySpace (Total p H) d) :
    supported j (retainedRow T (localP j) F k y) := by
  apply supported_adj j _ ((F (T (ins y))).adjoint (basisDir k))
  have he := congrArg (fun P=>P.adjoint) (local_factor (d:=d) j)
  rw [ContinuousLinearMap.adjoint_comp,←ins_adj,ContinuousLinearMap.adjoint_adjoint] at he
  exact congrArg (fun A=>A ((F (T (ins y))).adjoint (basisDir k))) he

end
end ColdStartV13.VisitTerminalCorrectedRow
#print axioms ColdStartV13.VisitTerminalCorrectedRow.material_eq
#print axioms ColdStartV13.VisitTerminalCorrectedRow.local_support
