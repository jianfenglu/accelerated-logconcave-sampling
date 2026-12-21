import ColdStartV13.VisitImpulseFullArrayCurrent
import ColdStartV13.VisitImpulseTestIntegrability

/-! Individual entries of the exact full-array skew tensor are bounded
on every physical tape. This is qualitative cutoff integrability,
independent of the sharp Hessian-table constants. -/
namespace ColdStartV13.VisitImpulseFullArrayEntryBound
open MeasureTheory
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.VisitImpulseFullArrayCurrent ColdStartV13.VisitImpulseFullArrayPair
open ColdStartV13.VisitImpulseNativeDeltaCurrent ColdStartV13.VisitCoefficientActualAngular
open ColdStartV13.VisitCoefficientZeroSkewOrbit ColdStartV13.VisitCoefficientFreshPhysicalCenter
open ColdStartV13.ImplicitRowBlockLift
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "I"=>Bool×Fin d

theorem entries (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p)
    (l:List (Clock C.p)) (j:Fin (size C.p C.H)) (a b:I) :
    ∃ B≥(0:ℝ),∀ y,‖field C hr hr1 x i l j a b y‖≤B := by
  let h:=endpoint (C.q^2)
  let P:=Real.exp (C.a*r^2*h)*(r*C.a*h)
  have hP:0≤P:=(norm_nonneg _).trans (VisitImpulseJointMatrix.bounded C hr hr1 x 0)
  let Ebd (k l:Fin d):ℝ:=‖(EuclideanSpace.proj k : E→L[ℝ]ℝ)‖*((1/2:ℝ)*P*‖basisDir l‖)
  have hB(k l:Fin d):0≤Ebd k l:=by unfold Ebd;positivity
  have hEntry(y:Tape C)(k l':Fin d):
      ‖ClockFittedAllSlots.entry ((1/2:ℝ) • matV C (center C.frame x i l y) hr hr1
        (VisitImpulseFullArrayPair.pair j y).1) k l'‖≤Ebd k l' := by
    let M:=matV C (center C.frame x i l y) hr hr1 (VisitImpulseFullArrayPair.pair j y).1
    let J: E→L[ℝ]ℝ:=EuclideanSpace.proj k
    change ‖J (((1/2:ℝ) • M) (basisDir l'))‖≤_
    have hM:‖(1/2:ℝ) • M‖≤(1/2:ℝ)*P:=by
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
      exact mul_le_mul_of_nonneg_left (VisitImpulseJointMatrix.bounded C hr hr1
        (center C.frame x i l y) (VisitImpulseFullArrayPair.pair j y).1) (by norm_num)
    exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((((1/2:ℝ) • M).le_opNorm (basisDir l')).trans
        (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))
  refine ⟨Ebd a.2 b.2+Ebd b.2 a.2,add_nonneg (hB _ _) (hB _ _),?_⟩
  intro y
  have hW:projectBlock false (join (VisitImpulseFullArrayPair.pair j y))=
      (VisitImpulseFullArrayPair.pair j y).1:=congrArg Prod.fst (cut_join _)
  rcases a with ⟨a,k⟩;rcases b with ⟨b,l'⟩
  cases a <;> cases b
  · change ‖(0:ℝ)‖≤Ebd k l'+Ebd l' k
    rw [norm_zero]
    exact add_nonneg (hB _ _) (hB _ _)
  · change ‖ClockFittedAllSlots.entry ((1/2:ℝ) • matV C (center C.frame x i l y) hr hr1
      (projectBlock false (join (VisitImpulseFullArrayPair.pair j y)))) k l'‖≤Ebd k l'+Ebd l' k
    rw [hW]
    exact (hEntry y k l').trans (le_add_of_nonneg_right (hB _ _))
  · change ‖-ClockFittedAllSlots.entry ((1/2:ℝ) • matV C (center C.frame x i l y) hr hr1
      (projectBlock false (join (VisitImpulseFullArrayPair.pair j y)))) l' k‖≤Ebd k l'+Ebd l' k
    rw [hW,norm_neg]
    exact (hEntry y l' k).trans (le_add_of_nonneg_left (hB _ _))
  · change ‖(0:ℝ)‖≤Ebd k l'+Ebd l' k
    rw [norm_zero]
    exact add_nonneg (hB _ _) (hB _ _)

theorem mul_integrable (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (i:Clock C.p)
    (l:List (Clock C.p)) (j:Fin (size C.p C.H)) (a b:I) {ρ:Measure (Tape C)}
    {f:Tape C→ℝ} (hf:Integrable f ρ) :
    Integrable (fun y=>f y*field C hr hr1 x i l j a b y) ρ := by
  obtain ⟨K,hK,h⟩:=entries C hr hr1 x i l j a b
  have hM:Continuous (field C hr hr1 x i l j a b):=(VisitImpulseFullArrayCurrent.smooth C hr hr1 x i l j a b).continuous
  apply (hf.norm.const_mul K).mono' (hf.aestronglyMeasurable.mul hM.aestronglyMeasurable)
  apply ae_of_all
  intro y
  change ‖f y*field C hr hr1 x i l j a b y‖≤K*‖f y‖
  rw [norm_mul,mul_comm K]
  exact mul_le_mul_of_nonneg_left (h y) (norm_nonneg _)

end
end ColdStartV13.VisitImpulseFullArrayEntryBound
#print axioms ColdStartV13.VisitImpulseFullArrayEntryBound.entries
#print axioms ColdStartV13.VisitImpulseFullArrayEntryBound.mul_integrable
