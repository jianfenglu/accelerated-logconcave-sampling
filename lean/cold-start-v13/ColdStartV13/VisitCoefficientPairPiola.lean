import ColdStartV13.VisitCoefficientInitialPiola
import ColdStartV13.VisitCoefficientLocalZeroFibre
import ColdStartV13.VisitFreshScheduledLag
namespace ColdStartV13.VisitCoefficientPairPiola
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitFreshPhysicalTriple
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientLocalZeroFibre ColdStartV13.VisitCoefficientInitialPiola
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "W" => V (Option Bool×Fin d)
local notation "Y" => X×X

def I (d : ℕ) : (Space d×Space d)→L[ℝ]V (Option Bool×Fin d) :=
   (includeBlock (some false)).comp (ContinuousLinearMap.fst ℝ (Space d) (Space d))+
   (includeBlock (some true)).comp (ContinuousLinearMap.snd ℝ (Space d) (Space d))
def R (d : ℕ) : V (Option Bool×Fin d)→L[ℝ](Space d×Space d) :=
   (projectBlock (some false)).prod (projectBlock (some true))
def tape (F : W→W→L[ℝ]W) (k : Option Bool×Fin d) (r : ℝ) (x : X) (a : Y) :=
   R d (phi F k (Y0 r x a.1 a.2))

theorem readport {m : ℕ} (i j : Fin m) (x : X) : readBlock i (port j x) = if i=j then x else 0 := by
  ext k
  change port j x (i,k) = _
  rw [port_at]
  split_ifs <;> rfl

theorem projection {p H : ℕ} (j : Fin (size p H)) : (localP (d:=d) j).comp (localP j).adjoint=(I d).comp (R d) := by
  let a := (noise j).castSucc
  let b := (active j).castSucc
  have hab : a≠b := fun h=>noise_ne_active j (Fin.castSucc_injective _ h)
  have ha : (readBlock (d:=d) a).adjoint=port a := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  have hb : (readBlock (d:=d) b).adjoint=port b := by rw [←port_adj,ContinuousLinearMap.adjoint_adjoint]
  have hP : (localP (d:=d) j).adjoint=(port a).comp (projectBlock (some false))+(port b).comp (projectBlock (some true)) := by
    change (((includeBlock (some false)).comp (readBlock a)) + ((includeBlock (some true)).comp (readBlock b))).adjoint=_
    rw [map_add,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,inc_adj,inc_adj,ha,hb]
  ext1 z
  rw [ContinuousLinearMap.comp_apply,hP]
  change (includeBlock (some false)) (readBlock a (port a _+port b _))+(includeBlock (some true)) (readBlock b (port a _+port b _))=_
  simp only [map_add,readport,ite_eq_right hab,ite_eq_right hab.symm,zero_add,add_zero]
  rfl

theorem compressed {p H : ℕ} (j : Fin (size p H)) (F : W→W→L[ℝ]W) (hF : ContDiff ℝ 2 F)
    (k : Option Bool×Fin d) (r : ℝ) (x : X) (a : Y) :
    let T := Y0 r x a.1 a.2
    gauss F (localP j) k T (slots a.1 a.2)=
      inner ℝ a.1 (tape F k r x a).1+inner ℝ a.2 (tape F k r x a).2-
        LinearMap.trace ℝ Y (fderiv ℝ (tape F k r x) a).toLinearMap := by
  intro T
  let D := fderiv ℝ (phi F k) T
  have hd : fderiv ℝ (tape F k r x) a=(R d).comp (D.comp (I d)) := by
    have hj := ((phi_smooth F hF k).differentiable (by decide) T).hasFDerivAt
    exact ((R d).hasFDerivAt.comp a (hj.comp a ((I d).hasFDerivAt.const_add (includeBlock none (r⁻¹ • x))))).fderiv
  have hi (v : W) : inner ℝ (slots a.1 a.2) v = inner ℝ a.1 ((R d) v).1 +inner ℝ a.2 ((R d) v).2 := by
    rw [slots,inner_add_left,←(includeBlock (ι:=Fin d) (some false)).adjoint_inner_right,←(includeBlock (ι:=Fin d) (some true)).adjoint_inner_right,inc_adj,inc_adj]
    rfl
  unfold gauss
  rw [projection,hd,hi]
  change _ -LinearMap.trace ℝ W ((D.comp (I d)).toLinearMap.comp (R d).toLinearMap)=_
  rw [LinearMap.trace_comp_comm']
  rfl
end
end ColdStartV13.VisitCoefficientPairPiola
#print axioms ColdStartV13.VisitCoefficientPairPiola.compressed

