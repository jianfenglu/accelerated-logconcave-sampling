import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalNativeNorm

/-! The entire tested native W, on every original raw input, equals the
single liftField along the very same retained slots. This uses no off-path
triangle or dimension times a row supremum. The fitted tape equivalence
is used itself in both coordinates, not a second existential choice. -/
namespace ColdStartV13.V0808GainPhysicalTrace
open Set Finset
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitTriangularTrace ColdStartV13.VisitStackProgramRoutes
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackTapeIso
open ColdStartV13.VisitStackArrayRows ColdStartV13.VisitStackScalarColumn
open ColdStartV13.VisitStackFlatRows ColdStartV13.VisitStackPhysicalJetField
open ColdStartV13.VisitTraceExtension
open scoped ContDiff BigOperators
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d
local notation "A" => Array X n
local notation "T" => Tape X n
local notation "S" => State d m

/-- Use all ambient W components together. In particular the test has
exactly the original raw point on the right and no inverse or resampling. -/
theorem norm_eq (s : Slots m n) (hs : s.rows.Nodup) (P : Program X n)
    (e : T ≃ T) (he : ∀ z,e z=VisitStackScaledPath.chart P z)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (y : S) (b : Fin m → ℝ) (z : X) :
    let E := VisitNativeTraceReinsertion.chart s hs e
    let v := fromRows (fun i=>b (label s i))
    ‖dArray E y (lift b z)-lift b z‖^2 =
      ‖flatten (d:=d) (liftField P (colArray v z) (y.1,selectArray s y.2))‖^2 := by
  intro E v
  let t := tapeIso (E:=X) n
  let c : X×A ≃ X×A := t.toEquiv.trans (e.trans t.symm.toEquiv)
  have hc (x : X×A) : c x=(x.1,observedArray P x) := by
    rcases x with ⟨x,a⟩
    change t.symm (e (t (x,a)))=(x,observedArray P (x,a))
    apply t.injective
    rw [t.apply_symm_apply,he]
    change VisitStackScaledPath.chart P (packCLM n (x,a))=packCLM n (x,observedArray P (x,a))
    rw [packCLM_apply,packCLM_apply]
    exact packed_chart_split P x a
  have hE : E=fullFor s hs c := by
    have h : e=t.symm.toEquiv.trans (c.trans t.toEquiv) := by
      apply Equiv.ext
      intro w
      change e w=t (t.symm (e (t (t.symm w))))
      rw [t.apply_symm_apply,t.apply_symm_apply]
    exact congrArg (VisitNativeTraceReinsertion.chart s hs) h
  have hD : ContDiff ℝ 3 c := t.symm.contDiff.comp (heD.comp t.contDiff)
  have hFull : Differentiable ℝ (fullFor s hs c) := hE ▸
    ((parallelChart_jets s.pack s.fill (pack_fill s hs) e heD heI).1).differentiable (by norm_num)
  have hp (x : X×A) : (c x).1=x.1 :=
    (show (c x).1=(x.1,observedArray P x).1 from congrArg (fun y : X×A=>y.1) (hc x))
  have hObs (x : X×A) : (c x).2=observedArray P x :=
    congrArg (fun y : X×A=>y.2) (hc x)
  have hNorm :=
    V0808GainPhysicalNativeNorm.actual s hs P c hp hObs
      (hD.differentiable (by norm_num)) hFull y.1 z y.2 b
  have hValue :
      ‖dArray E y (lift b z)-lift b z‖^2=
        ‖dArray (fullFor s hs c) y (lift b z)-lift b z‖^2 :=
    congrArg (fun F : S≃S=>‖dArray F y (lift b z)-lift b z‖^2) hE
  exact hValue.trans hNorm

/-- The very same clock/port injection bounds the tested column without
a dimension or cardinality penalty. -/
theorem restrict_sq (s : Slots m n) (b : Fin m→ℝ) :
    ‖fromRows (fun i=>b (label s i))‖^2≤∑ k, (b k)^2 := by
  have h0 : 0≤∑ k, (b k)^2 := sum_nonneg (fun k _=>sq_nonneg (b k))
  have hM : ‖fromRows (fun i=>b (label s i))‖≤Real.sqrt (∑ k,(b k)^2) := by
    apply max_le_all_rows
    intro i
    rw [read_fromRows,Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) h0).2
    rw [sq_abs]
    exact single_le_sum (fun k _=>sq_nonneg (b k)) (mem_univ (label s i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hM 2).trans_eq (Real.sq_sqrt h0)

#print axioms norm_eq
#assert_standard_axioms ColdStartV13.V0808GainPhysicalTrace.norm_eq
#print axioms restrict_sq
#assert_standard_axioms ColdStartV13.V0808GainPhysicalTrace.restrict_sq
end
end ColdStartV13.V0808GainPhysicalTrace
