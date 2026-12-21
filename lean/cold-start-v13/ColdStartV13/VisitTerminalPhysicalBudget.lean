import ColdStartV13.VisitTerminalNativeBudget
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalPhysicalBudget
open ColdStartV13.VisitTerminalCharts ColdStartV13.VisitTerminalNativeBudget
open ColdStartV13.VisitTerminalPhysicalPath ColdStartV13.VisitTerminalUnitBudget
open ColdStartV13.VisitTerminalFullRows ColdStartV13.VisitTerminalZero ColdStartV13.VisitTerminalOneCoefficient
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitCoefficientMaterialLaw
open private block from ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitTerminalScheduledBorel
open ColdStartV13.VisitTerminalSourceTable ColdStartV13.VisitTerminalBorelSource
open ColdStartV13.GibbsCurvature ColdStartV13.VisitPositionHessianRoot ColdStartV13.VisitCoefficientJointFramePrice
open ColdStartV13.V13PosteriorForce ColdStartV13.ForceMixing
open scoped Topology
open ColdStartV13.VisitTerminalSelectedTable
open ColdStartV13.VisitTerminalScheduled
open ColdStartV13.VisitCoefficientScheduledBank ColdStartV13.VisitTerminalNativeHessian
open ColdStartV13.KineticPhaseEntropyBudget ColdStartV13.TauCetiPort InformationTheory
open Finset Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientSplitArray ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientOmegaPrice
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledPathRenderer
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitActualPathHessianPrice
open ColdStartV13.VisitActualPathPriceExternal ColdStartV13.ClockPathSpareRieszBank
open ColdStartV13.VisitSparePrecisionSpeed ColdStartV13.VisitMomentumRegression ColdStartV13.OuterTableColumns
open scoped ENNReal
open ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitPrecisionAverage
open ColdStartV13.ClockScheduledHstarPrice
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

variable {M : Type*} [Fintype M]
def Controlled {m : ℕ} (μ : Measure X) (p : ℝ) (e h : Fin (m+1)→ℝ)
    (B : M→ArraySpace m d→ℝ) (N : M→ArraySpace m d→ArraySpace m d) (G : ℝ≥0∞) : Prop :=
  G≠⊤ → let β := precisionGain p
         let law := (sourceRetainedJoint μ (axis β e) β).fst
         let F := fun y=>∑i,(material μ β e h (B i) (N i) y)^2
         Integrable F law ∧ ENNReal.ofReal (∫y,F y ∂law)≤G

/-- Native local active coefficient only. The compact derivative chart,
physical source endpoints, inactive fresh test, spare projection, true
unit-window cost and KL are all derived. -/
theorem local_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H)) {s p₀ : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6)
    (B : M→C.Y→ℝ) (N : M→C.Y→C.Y) (hB : ∀i,ContDiff ℝ 1 (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (hSupport : ∀i y,supported j (N i y)) (D : ℝ≥0∞) (hD : D≠⊤) :
    (∀ᵐ p ∂volume.restrict (Icc p₀ (p₀+1)),∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) 1),
      Controlled μ p (full (gain p) (localRetained ζ j s θ))
        (tangent (gain p) (localRetained ζ j s θ) (localDirection ζ j s))
        B N (testCost C t u μ x (localChart ζ j θ) s p D)) →
    fullEnergy μ (dir ζ) (amp ζ s) B N p₀ ≤ 2*zeroEnergy μ (dir (start ζ j)) (amp (start ζ j) s) B N+
      4*D*klDiv μ (stdGaussian X) := by
  intro hm
  let e := fun p θ=>full (gain p) (localRetained ζ j s θ)
  let h := fun p θ=>tangent (gain p) (localRetained ζ j s θ) (localDirection ζ j s)
  have H := uniform C ht u μ hKL x (localChart ζ j) (fun _=>s) (fun _=>hs) (local_chart_meas ζ j s)
    hp hmax (by norm_num : (0:ℝ)≤1) (dir (start ζ j)) (dir ζ) (normalized_unit C.p1 _ _) (normalized_unit C.p1 _ _)
    (amplitude_bound (norm_sq_bounds C.p1 _ _).2 s) (amplitude_bound (norm_sq_bounds C.p1 _ _).2 s) e h
    (fun _ hpp=>VisitTerminalPhysicalPath.local_path C.p1 ζ j hs hpp) B N hB hN
    (Or.inr (fun i y k=>support_zero ζ j (N i y) (hSupport i y) k)) D hD hm
  norm_num at H ⊢
  exact H

/-- Native continuous-initial coefficient takes its true zero-length fresh
source; no unsupported row test on the initial block. -/
theorem initial_price (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (ζ : Reduction C.p C.H) {s p₀ : ℝ} (hs : s∈Icc (0:ℝ) (1/16))
    (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6)
    (B : M→C.Y→ℝ) (N : M→C.Y→C.Y) (hB : ∀i,ContDiff ℝ 1 (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (D : ℝ≥0∞) (hD : D≠⊤) :
    (∀ᵐ p ∂volume.restrict (Icc p₀ (p₀+1)),∀ᵐ θ ∂volume.restrict (Ioc 0 s),
      Controlled μ p (full (gain p) (retained C.p C.H ζ θ)) (tangent (gain p) (retained C.p C.H ζ θ) (bare C.p C.H ζ))
        B N (testCost C t u μ x ζ θ p D)) →
    fullEnergy μ (dir ζ) (amp ζ s) B N p₀ ≤ 2*zeroEnergy μ (dir ζ) 0 B N+
      ENNReal.ofReal (4*s^2)*D*klDiv μ (stdGaussian X) := by
  intro hm
  let e := fun p θ=>full (gain p) (retained C.p C.H ζ θ)
  let h := fun p θ=>tangent (gain p) (retained C.p C.H ζ θ) (bare C.p C.H ζ)
  let S := clip (1/16)
  have hR (i) : Measurable (fun θ=>retained C.p C.H ζ (S θ) i) := (clip_meas _).mul_const _
  have hm' : ∀ᵐ p ∂volume.restrict (Icc p₀ (p₀+1)),∀ᵐ θ ∂volume.restrict (Ioc 0 s),
      Controlled μ p (e p θ) (h p θ) B N (testCost C t u μ x ζ (S θ) p D) := by
    filter_upwards [hm] with p hmp
    filter_upwards [hmp,ae_restrict_mem measurableSet_Ioc (μ:=volume)] with θ ht hdom
    simpa only [S,clip_eq ⟨hdom.1.le,hdom.2.trans hs.2⟩] using ht
  have H := uniform C ht u μ hKL x (fun _=>ζ) S (fun θ=>clip_mem (by norm_num) θ) hR hp hmax hs.1
    (dir ζ) (dir ζ) (normalized_unit C.p1 _ ζ) (normalized_unit C.p1 _ ζ)
    (amplitude_bound (norm_sq_bounds C.p1 _ ζ).2 0) (amplitude_bound (norm_sq_bounds C.p1 _ ζ).2 s) e h
    (fun _ hpp=>VisitTerminalPhysicalPath.initial_path C.p1 ζ hs hpp) B N hB hN (Or.inl (start_amp_zero ζ)) D hD hm'
  simpa only [start_amp_zero,sub_zero] using H
end
end ColdStartV13.VisitTerminalPhysicalBudget
#print axioms ColdStartV13.VisitTerminalPhysicalBudget.local_price
#print axioms ColdStartV13.VisitTerminalPhysicalBudget.initial_price
