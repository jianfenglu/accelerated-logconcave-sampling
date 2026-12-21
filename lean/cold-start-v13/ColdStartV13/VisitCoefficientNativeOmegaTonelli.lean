import ColdStartV13.VisitCoefficientNativeResidualBorel
import ColdStartV13.VisitCoefficientOmegaResidual

namespace ColdStartV13.VisitCoefficientNativeOmegaTonelli
open Set Finset Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitCoefficientActiveBudget (physical_gain)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained initial_path)
open ColdStartV13.VisitCoefficientInitialEndpoint (energyAt)
open ColdStartV13.VisitCoefficientOmegaResidual (avg)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (hi)
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "T" => ℝ×(X×ℝ)
local notation "A" C:max => ArraySpace (Total (Data.p C) (Data.H C)+1) d

def clipLen (s : ℝ) : ℝ := max 0 (min (1/16) s)

theorem clip_mem (s : ℝ) : clipLen s∈Icc (0:ℝ) (1/16) :=
  ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_eq {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) : clipLen s=s := by
  rw [clipLen,min_eq_right hs.2,max_eq_right hs.1]

theorem survival_support (d step : ℕ) :
    ∀ᵐ s ∂ClockSurvivalTablePrice.survivalMeasure d step,s∈Icc (0:ℝ) (1/16) := by
  have h : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) hi),s∈Icc (0:ℝ) (1/16) :=
    (ae_restrict_mem measurableSet_Ioo).mono (fun _ hs=>⟨hs.1.le,hs.2.le⟩)
  exact (withDensity_absolutelyContinuous _ _).ae_le h

/-- Exact θ=1 source test as a Borel function of every survival/clipped
length, true retained side and finite bracket precision. Clipping is
identity on Ω support and is not a change to the physical law. -/
theorem energy_meas {I : Type*} [Fintype I] (C : Data d) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (B : I→X→(A C)→ℝ) (N : I→X→(A C)→(A C))
    (hB : ∀j,Measurable (Function.uncurry (B j))) (hN : ∀j,Continuous (Function.uncurry (N j))) :
    Measurable (fun w : T=>energyAt (Λ.condKernel w.2.1) (gain (max 10 w.2.2))
      (full (gain (max 10 w.2.2)) (retained C.p C.H ζ (clipLen w.1)))
      (fun j=>B j w.2.1) (fun j=>N j w.2.1)) := by
  let x : T→X := fun w=>w.2.1
  have hx : Measurable x := measurable_fst.comp measurable_snd
  let K : Kernel T X := Λ.condKernel.comap x hx
  let β : T→ℝ := fun w=>gain (max 10 w.2.2)
  let e : T→Fin (Total C.p C.H+1)→ℝ := fun w=>full (β w) (retained C.p C.H ζ (clipLen w.1))
  have hb : Measurable β := by unfold β gain; fun_prop
  have hClip : Measurable (fun w : T=>clipLen w.1) := by unfold clipLen; fun_prop
  have hGain (w : T) := physical_gain (le_max_left (10:ℝ) w.2.2)
  have he (j) : Measurable (fun w=>e w j) := by
    have hr (j : Fin (Total C.p C.H)) :
        Measurable (fun w : T=>retained C.p C.H ζ (clipLen w.1) j) :=
      hClip.mul measurable_const
    induction j using Fin.lastCases with
    | last =>
      simp only [e,full,Fin.lastCases_last]
      exact ((hb.pow_const 2).sub (Finset.measurable_sum _ (fun j _=>(hr j).pow_const 2))).sqrt
    | cast j => simpa only [e,full,Fin.lastCases_castSucc] using hr j
  have hel (w : T) : (∑ j,e w j^2)=(β w)^2 := by
    have hβ : (1:ℝ)/2≤(β w)^2 := by
      change (1:ℝ)/2≤(gain (max 10 w.2.2))^2
      rw [(hGain w).2.1,le_div_iff₀ (by linarith [le_max_left (10:ℝ) w.2.2])]
      linarith [le_max_left (10:ℝ) w.2.2]
    exact (initial_path C.p1 ζ (clip_mem w.1) hβ).1
  have h := VisitCoefficientNativeResidualBorel.energy_meas K β hb (fun w=>(hGain w).1)
    (fun w=>(hGain w).2.2) e he hel x hx B N hB hN
  simpa only [K,x,Kernel.comap_apply,β,e] using h

/-- Genuine Tonelli reorder of the precision bracket and the physical
retained position. The equality only uses Borel regularity on exactly
the clipped version, with the same `max 10 p` on both sides. -/
theorem swap (C : Data d) (step : ℕ) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (F : ℝ→X→ℝ→ℝ≥0∞) (hF : Measurable (fun z : T=>F (clipLen z.1) z.2.1 (max 10 z.2.2))) :
    avg C step Λ F=
      ∫⁻ s,∫⁻ p,∫⁻ x,F s x (max 10 p) ∂Λ.fst ∂bracketMeasure C.L
        ∂ClockSurvivalTablePrice.survivalMeasure d step := by
  let : SFinite (bracketMeasure C.L) := by unfold bracketMeasure;infer_instance
  unfold avg
  apply lintegral_congr_ae
  filter_upwards [survival_support d step] with s hs
  have h : Measurable (fun z : X×ℝ=>F (clipLen s) z.1 (max 10 z.2)) :=
    hF.comp ((measurable_const (a:=s)).prodMk (measurable_id : Measurable (id : X×ℝ→X×ℝ)))
  have hm : Measurable (Function.uncurry (fun x : X=>fun p : ℝ=>F s x (max 10 p))) := by
    rw [show Function.uncurry (fun x : X=>fun p : ℝ=>F s x (max 10 p))=
      (fun z : X×ℝ=>F s z.1 (max 10 z.2)) from funext (fun ⟨_,_⟩=>rfl)]
    simpa only [clip_eq hs] using h
  exact lintegral_lintegral_swap hm.aemeasurable

end
end ColdStartV13.VisitCoefficientNativeOmegaTonelli
#print axioms ColdStartV13.VisitCoefficientNativeOmegaTonelli.clip_mem
#print axioms ColdStartV13.VisitCoefficientNativeOmegaTonelli.clip_eq
#print axioms ColdStartV13.VisitCoefficientNativeOmegaTonelli.survival_support
#print axioms ColdStartV13.VisitCoefficientNativeOmegaTonelli.energy_meas
#print axioms ColdStartV13.VisitCoefficientNativeOmegaTonelli.swap
