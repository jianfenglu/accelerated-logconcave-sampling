import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.V0808InitialRawPhase
import ColdStartV13.V0808ZeroClockProduct
import ColdStartV13.V0808ZeroClockMomentum
import ColdStartV13.VisitNativeTraceRead
/-! The scaled genuine spare Eulerian score on every point of the actual
selected array chart, not only on an almost-everywhere conditional law. -/
namespace ColdStartV13.V0808DirectNativeScheduledSpare
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift lift_isometry)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitSparePhysical (basis basis_unit basis_adjoint observedColumn precisionGain)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitInitialReferencePDE (rdens)
open ColdStartV13.VisitNativeTranslatedReference (reference_density)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitFullArrayChart (replaceRow positive_C2_density_of_chart)
open ColdStartV13.VisitNativeTraceRead (atom peek peek_atom)
open ColdStartV13.ComparisonPhysicalDraws (readBlock readBlock_apply)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.V0808ClosedNativeChart (slice root)
open ColdStartV13.V0808ClosedNativeReference (logRef)
open ColdStartV13.V0808InitialRawPhase (rawRead)
open ColdStartV13.V0808ZeroClockProduct (momentum)
open ColdStartV13.VisitNativeTranslatedReference (ref)
open ColdStartV13.VisitNativePairAdjoints (dir)

noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem actual (C : Data d) (hn : 0<n) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (P : Measure X) [IsProbabilityMeasure P] (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀y,0<k y) (η : Fin n→ℝ) (hη : ∑i,(η i)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (E : S≃S) (he : ∀y,E y=slice C t y) :
    let β := precisionGain p
    let j := Fin.last n
    let b := observedColumn (spareCompletion η) j β
    let α := (Real.sqrt (β^2-∑i,(η i)^2))⁻¹
    let L := fun y=>Real.log (obs E (raw k b) y)-logRef P (t,y)
    ∀y v,dir L (α • atom j v) (E y)=inner ℝ (momentum k β (rawRead b y)) v := by
  intro β j b α L y v
  let i : Fin (n+1) := 0
  let R := root (d:=d) (n:=n)
  have hij : i≠j := by
    intro h
    have hh := congrArg Fin.val h
    change 0=n at hh
    omega
  have hr (w : A) : R.adjoint w=readBlock i w := by
    ext l
    change (lift (basis i)).adjoint w l=(readBlock i w) l
    rw [basis_adjoint,readBlock_apply]
  obtain ⟨e,he'⟩ := V0808ClosedNativeChart.smooth (n:=n) C
  obtain ⟨hfwd,hC,hI⟩ := he' t ht
  have hEq : E=e t := Equiv.ext (fun w=>(he w).trans (hfwd w).symm)
  rw [←hEq] at hC hI
  have hzero (w : X) : R.adjoint (atom j w).2=0 := by
    rw [hr]
    change peek i (atom j w)=0
    rw [peek_atom,ite_eq_right hij]
  have hread (w : X) : readBlock j (R w)=0 := by
    change peek j (atom i w)=0
    rw [peek_atom,ite_eq_right (Ne.symm hij)]
  let m := V0808ClosedNativeChart.momentum C (2*t)
  have hOn (z : S) : E z=replaceRow R m z := he z
  have hsp (w : S) : peek j (E w)=peek j w := by
    rw [hOn]
    change readBlock j (w.2+R (m w.1 (R.adjoint w.2)-R.adjoint w.2))=readBlock j w.2
    rw [map_add,hread,add_zero]
  have hshift (z : S) (w : X) : E (z+atom j w)=E z+atom j w := by
    rw [hOn,hOn]
    apply Prod.ext
    · rfl
    · change z.2+(atom j w).2+
        R (m (z.1+0) (R.adjoint (z.2+(atom j w).2))-R.adjoint (z.2+(atom j w).2))=
        z.2+R (m z.1 (R.adjoint z.2)-R.adjoint z.2)+(atom j w).2
      simp only [map_add,hzero,add_zero]
      abel
  have hδ : 0<1-t^2 := by nlinarith only [ht.1,ht.2,mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  let T := t • R.adjoint
  have hz (w : X) : T (atom j w).2=0 := by
    change t • R.adjoint (atom j w).2=0
    rw [hzero,smul_zero]
  let F := fun z=>Real.log (obs E (raw k b) z/ref P (1-t^2) T z)
  have h := VisitGainNativeSpare.score P hδ T k hk hkP b E hC hI j hz hsp hshift y v
  change dir F (atom j v) (E y)=b j*inner ℝ (VisitGainNativeSpare.momentum k b y) v at h
  have hRaw := raw_jets k hk hkP b
  let : (vol d (n+1)).IsAddHaarMeasure := by unfold vol;infer_instance
  have hObs := positive_C2_density_of_chart (vol d (n+1)) E hC hI (raw k b) hRaw.1 hRaw.2
  have hRef := reference_density P hδ T
  have hLF : L=F := funext (fun z=>(Real.log_div (hObs.2.2 z).ne' (hRef.2.2 z).ne').symm)
  have hs : dir F (α • atom j v) (E y)=α*dir F (atom j v) (E y) := by
    unfold dir
    rw [map_smul,smul_eq_mul]
  have hZ : momentum k β (rawRead b y)=β⁻¹ • VisitGainNativeSpare.momentum k b y := by
    unfold momentum VisitGainNativeSpare.momentum rawRead
    rw [map_smul]
    rfl
  rw [hLF,hs,h,hZ,real_inner_smul_left,←mul_assoc,
    show α*b j=β⁻¹ from V0808ZeroClockMomentum.factor η hη hp]
end
end ColdStartV13.V0808DirectNativeScheduledSpare
#assert_standard_axioms ColdStartV13.V0808DirectNativeScheduledSpare.actual
#print axioms ColdStartV13.V0808DirectNativeScheduledSpare.actual
