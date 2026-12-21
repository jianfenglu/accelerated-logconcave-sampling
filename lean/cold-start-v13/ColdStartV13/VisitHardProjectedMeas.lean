import ColdStartV13.VisitHardCorrectionWindow
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace ColdStartV13.VisitHardProjectedMeas
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open scoped MeasureTheory ProbabilityTheory
noncomputable section
variable {I : Type*} [Fintype I]
local notation "X" => V I
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

theorem observed_absolute_meas (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X)
    [IsMarkovKernel κ] (c a v : ℝ) (ρ : ℝ→X→Measure X)
    (hLo : ∀ p ∈ Icc a (a+1), ∀ x, ρ p x = ((κ x).prod Γ).map (observedPair (ouPrecisionClock c v p)))
    (P : ℝ×S→ℝ) (hM : Measurable P) :
    let ζ := (volume : Measure ℝ).restrict (Icc a (a+1))
    AEStronglyMeasurable (fun s : ℝ×X => ∫ o, |P (s.1,(s.2,o))| ∂ρ s.1 s.2) (ζ.prod ν) := by
  intro ζ
  let t := ouPrecisionClock c v
  let η := κ.prod (Kernel.const X Γ)
  let raw := fun (p : ℝ) (x : X) (z : X×X) => |P (p,(x,observedPair (t p) z))|
  let E := fun (s : ℝ×X) => ∫ z, raw s.1 s.2 z ∂η s.2
  let η' : Kernel (ℝ×X) (X×X) := η.comap (Prod.snd : ℝ×X → X) measurable_snd
  have hPm : Measurable (fun s => |P s|) := continuous_abs.measurable.comp hM
  have hm' : Measurable (fun q : (ℝ×X)×(X×X) => raw q.1.1 q.1.2 q.2) := by
    have ht : Measurable t := by
      unfold t ouPrecisionClock VisitSparePrecisionSpeed.spareLogGain VisitSparePrecisionSpeed.spareVariance
      fun_prop
    apply hPm.comp
    refine (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk ?_)
    unfold observedPair OUIntegratedMark.clock
    fun_prop
  have hE : StronglyMeasurable E :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=η') (f:=fun s z => raw s.1 s.2 z) hm'.stronglyMeasurable
  apply hE.aestronglyMeasurable.congr
  have hin : ∀ᵐ s : ℝ×X ∂ζ.prod ν, s.1∈Icc a (a+1) :=
    (Measure.quasiMeasurePreserving_fst (μ:=ζ) (ν:=ν)).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hin] with s hs
  have hm : Measurable (fun o => |P (s.1,(s.2,o))|) :=
    hPm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have ho : Measurable (observedPair (E:=X) (t s.1)) := by unfold observedPair; fun_prop
  dsimp only [E,η]
  rw [Kernel.prod_apply,Kernel.const_apply,hLo _ hs s.2,integral_map ho.aemeasurable hm.aestronglyMeasurable]
end
end ColdStartV13.VisitHardProjectedMeas
#print axioms ColdStartV13.VisitHardProjectedMeas.observed_absolute_meas
