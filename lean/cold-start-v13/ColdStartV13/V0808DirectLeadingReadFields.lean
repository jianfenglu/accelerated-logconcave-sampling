import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectNativeProject
import ColdStartV13.V0808DirectLeadingWindow
import ColdStartV13.V0808DirectStarMeas
import ColdStartV13.VisitTerminalBorelJets

/-! Original joint absolute leading curvature payment. The signed conditional
expectation contracts history and the actual array only; its absolute value is
taken before integrating physical precision, and is paid by the written B_*.
This is the leading summand, not the direct remainder or mixed clock row. -/
namespace ColdStartV13.V0808DirectLeadingReadFields
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitTerminalBorelSource (read_joint)
open ColdStartV13.VisitTerminalBorelJets (z_joint)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
open ColdStartV13.V0808InitialHEBRootStarTable (star)
open ColdStartV13.V0808DirectLeadingWindow (written raw)
open ColdStartV13.V0808DirectNativeWindow (Tape Shared)
open ColdStartV13.V0808DirectNativeKernel (Param β e s x)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => X×(X×X)
local notation "I" => Icc (0:ℝ) (1/2)

def reads (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (a : Tape C) : Q :=
  let q := a.1.2
  (x q,(readBlock 0 a.2,z (Λ.condKernel (x q)) (β q) (normalizedRead (β q) (e C ζ q) a.2)))

theorem reads_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    Measurable (reads C Λ ζ) := by
  obtain ⟨hx,_,_,hb,_,hb',he,_⟩ := V0808DirectNativeKernel.parameters C ζ
  let Y := ArraySpace (Total C.p C.H+1) d
  let K : Kernel (Param d) X := Λ.condKernel.comap (x (d:=d)) hx
  let N := fun q : Param d×Y=>normalizedRead (β q.1) (e C ζ q.1) q.2
  have hN : Measurable N := read_joint β hb (e C ζ) he
  let Z := fun q : Param d×Y=>z (K q.1) (β q.1) (N q)
  have hZ : Measurable Z := (z_joint K β hb hb').comp (measurable_fst.prodMk hN)
  let R := fun a : Tape C=>(a.1.2,a.2)
  have hR : Measurable R := measurable_fst.snd.prodMk measurable_snd
  have hXZ : Measurable (fun a : Tape C=>x a.1.2) := hx.comp measurable_fst.snd
  have hRoot : Measurable (fun a : Tape C=>readBlock 0 a.2) :=
    (readBlock (d:=d) (0:Fin (Total C.p C.H+1))).continuous.measurable.comp measurable_snd
  exact hXZ.prodMk (hRoot.prodMk (by
    simpa only [Z,K,Kernel.comap_apply,N,R,Function.comp_def] using hZ.comp hR))

def cost (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) (a : Tape C) : ℝ≥0∞ :=
  ENNReal.ofReal (s a.1.2)*star C (clip (1/2) a.1.1) (reads C Λ ζ a)


set_option maxHeartbeats 700000 in
theorem cost_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H) :
    Measurable (cost C Λ ζ) := by
  let P : Tape C→Param d := fun a=>a.1.2
  let S : Tape C→ℝ := s ∘ P
  let R : Tape C→ℝ×Q := fun a=>(a.1.1,reads C Λ ζ a)
  let V : ℝ×Q→ℝ≥0∞ := fun w=>V0808InitialHEBRootStarTable.star C (clip (1/2) w.1) w.2
  have hP : Measurable P := measurable_fst.snd
  have hT : Measurable (fun a : Tape C=>a.1.1) := measurable_fst.fst
  have hR : Measurable R := hT.prodMk (reads_meas C Λ ζ)
  have hV : Measurable V := (V0808DirectStarMeas.actual C).measurable
  have hs : Measurable (s (d:=d)) := (V0808DirectNativeKernel.parameters C ζ).2.2.1
  have hS : Measurable S := hs.comp hP
  have hC : Measurable (V ∘ R) := hV.comp hR
  change Measurable (fun a=>ENNReal.ofReal (S a)*(V ∘ R) a)
  exact hS.ennreal_ofReal.mul hC

theorem cost_finite (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (a : Tape C) : cost C Λ ζ a≠⊤ := by
  unfold cost V0808InitialHEBRootStarTable.star
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

end
end ColdStartV13.V0808DirectLeadingReadFields
#assert_standard_axioms ColdStartV13.V0808DirectLeadingReadFields.reads_meas
#print axioms ColdStartV13.V0808DirectLeadingReadFields.reads_meas
#assert_standard_axioms ColdStartV13.V0808DirectLeadingReadFields.cost_meas
#print axioms ColdStartV13.V0808DirectLeadingReadFields.cost_meas
#assert_standard_axioms ColdStartV13.V0808DirectLeadingReadFields.cost_finite
#print axioms ColdStartV13.V0808DirectLeadingReadFields.cost_finite
