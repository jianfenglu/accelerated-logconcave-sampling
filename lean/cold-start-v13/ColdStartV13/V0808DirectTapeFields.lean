import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808DirectNativeKernel
import ColdStartV13.V0808DirectNativeWindow
import ColdStartV13.V0808DirectPhysicalBorel
import ColdStartV13.VisitTerminalBorelJets
import ColdStartV13.V0808DirectLeadingReadFields
/-! The single actual initial time-window carrier with its two proved
Lag/Delta square bills. All fields are the same native observations,
not measurable replacements or an independent Gaussian. -/
namespace ColdStartV13.V0808DirectTapeFields
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.V0808DirectNativeKernel

open ColdStartV13.V0808DirectNativeWindow (Tape)
open ColdStartV13.V0808DirectPhysicalBorel

open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitTerminalBorelJets (z_joint)
open ColdStartV13.VisitTerminalBorelSource (read_joint)



open ColdStartV13.VisitTerminalCharts (clip_eq)
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "I" => Icc (0:ℝ) (1/2)

def render (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (q : Tape C) : TestParam d :=
  let u := q.1.2
  let t := q.1.1
  let r := (0:Fin (Total C.p C.H)).castSucc
  (t,((s u,x u),(readBlock r q.2,z (Λ.condKernel (x u)) (β u) (normalizedRead (β u) (e C ζ u) q.2))))

theorem render_meas (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) :
    Measurable (render C Λ ζ) := by
  let P : Tape C→Param d := fun a=>a.1.2
  let R := V0808DirectLeadingReadFields.reads C Λ ζ
  have hP : Measurable P := measurable_fst.snd
  have hT : Measurable (fun a : Tape C=>a.1.1) := measurable_fst.fst
  have hs : Measurable (s (d:=d)) := (parameters C ζ).2.2.1
  have hS : Measurable (fun a : Tape C=>s a.1.2) := hs.comp hP
  have hR : Measurable R := V0808DirectLeadingReadFields.reads_meas C Λ ζ
  have hslot : ((0:Fin (Total C.p C.H)).castSucc : Fin (Total C.p C.H+1))=0 := Fin.ext (by simp)
  unfold render
  simp only [hslot]
  change Measurable (fun a : Tape C=>(a.1.1,((s a.1.2,(R a).1),(R a).2)))
  exact hT.prodMk ((hS.prodMk hR.fst).prodMk hR.snd)

theorem lag_meas (C : Data d) : Measurable (hZ C ∘ clipped) := lag_clipped_meas C

theorem delta_meas (C : Data d) : Measurable (Δ C ∘ clipped) := delta_clipped_meas C

def lagSq (C : Data d) (q : TestParam d) := ENNReal.ofReal (‖hZ C (clipped q)‖^2)
def deltaSq (C : Data d) (q : TestParam d) := ENNReal.ofReal (‖Δ C (clipped q)‖^2)
def pertSq (C : Data d) (q : TestParam d) := ENNReal.ofReal (‖perturbation C (clipped q)‖^2)

theorem perturbation_bound (C : Data d) (q : TestParam d) :
    pertSq C q≤2*(lagSq C q+deltaSq C q) := by
  have h := clipClock_mem q.1
  have hh : |(clipped q).1|≤1 := by
    change |clipClock q.1|≤1
    rw [abs_of_nonneg h.1]
    linarith [h.2]
  let u := Δ C (clipped q)
  let v := hZ C (clipped q)
  have hN : ‖(clipped q).1 • u+v‖≤‖u‖+‖v‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg u)).trans_eq (one_mul _)
  have he : ‖(clipped q).1 • u+v‖^2≤2*(‖u‖^2+‖v‖^2) :=
    (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans (by nlinarith only [sq_nonneg (‖u‖-‖v‖)])
  have ht := ENNReal.ofReal_le_ofReal he
  change pertSq C q≤ENNReal.ofReal (2*(‖Δ C (clipped q)‖^2+‖hZ C (clipped q)‖^2)) at ht
  rwa [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),add_comm,ENNReal.ofReal_ofNat] at ht

#print axioms render_meas
#print axioms lag_meas
#print axioms delta_meas
#print axioms perturbation_bound
end
end ColdStartV13.V0808DirectTapeFields

#assert_standard_axioms ColdStartV13.V0808DirectTapeFields.render_meas
#assert_standard_axioms ColdStartV13.V0808DirectTapeFields.perturbation_bound
