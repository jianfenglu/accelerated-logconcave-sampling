import ColdStartV13.VisitGainTimeInitialDirectBorel
import ColdStartV13.VisitGainTimeInitialWindowMeasure
import ColdStartV13.VisitGainTimeInitialAvWindow

/-! The single actual initial time-window carrier with its two proved
Lag/Delta square bills. All fields are the same native observations,
not measurable replacements or an independent Gaussian. -/
namespace ColdStartV13.VisitGainTimeInitialWindowFields
open Set MeasureTheory ProbabilityTheory InformationTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitInitialEntropyProductParams
open ColdStartV13.VisitInitialEntropyActualAverage (actualAvg)
open ColdStartV13.VisitGainTimeInitialWindowMeasure (Tape)
open ColdStartV13.VisitGainTimeInitialDirectBorel
open ColdStartV13.VisitGainTimeInitialAvEnergy (polynomial budget)
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitTerminalBorelJets (z_joint)
open ColdStartV13.VisitTerminalBorelSource (read_joint)
open ColdStartV13.VisitInitialEntropyJointTest (clipClock clipClock_eq clipClock_mem clipClock_continuous)
open ColdStartV13.VisitInitialEntropyJointForce (delta_cont)
open ColdStartV13.VisitCoefficientInitialOmega (scoreEnergy deltaEnergy)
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
  obtain ⟨hx,_,hs,hb,_,hβ,hE,_⟩ := parameters C ζ
  let Y := ArraySpace (Total C.p C.H+1) d
  let K : Kernel (Param d) X := Λ.condKernel.comap (x (d:=d)) hx
  let N := fun q : Param d×Y=>normalizedRead (β q.1) (e C ζ q.1) q.2
  have hN : Measurable N := read_joint β hb (e C ζ) hE
  let Z := fun q : Param d×Y=>z (K q.1) (β q.1) (N q)
  have hZ : Measurable Z := (z_joint K β hb hβ).comp (measurable_fst.prodMk hN)
  let R : Tape C→Param d×Y := fun q=>(q.1.2,q.2)
  have hR : Measurable R := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hS : Measurable (fun q : Tape C=>(s q.1.2,x q.1.2)) :=
    (hs.prodMk hx).comp (measurable_snd.comp measurable_fst)
  have hA : Measurable (fun q : Tape C=>readBlock ((0:Fin (Total C.p C.H)).castSucc) q.2) :=
    (readBlock ((0:Fin (Total C.p C.H)).castSucc)).continuous.measurable.comp measurable_snd
  have h := (measurable_fst.comp measurable_fst).prodMk (hS.prodMk (hA.prodMk (hZ.comp hR)))
  change Measurable (fun q : Tape C=>(q.1.1,((s q.1.2,x q.1.2),
    (readBlock ((0:Fin (Total C.p C.H)).castSucc) q.2,
      z (Λ.condKernel (x q.1.2)) (β q.1.2) (normalizedRead (β q.1.2) (e C ζ q.1.2) q.2)))))
  simpa only [Z,K,Kernel.comap_apply,N,R,Function.comp_apply] using h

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
end ColdStartV13.VisitGainTimeInitialWindowFields
