import ColdStartV13.VisitTerminalPhysicalBudget
import ColdStartV13.VisitTerminalCharts
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalPhaseBudget
open ColdStartV13.VisitTerminalPhysicalBudget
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

/-- Aggregate a physical terminal inequality against exactly the phase law.
The right-hand side uses the joint entropy excess, not uniform fibre KL. -/
theorem phase (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (F G : X→ℝ≥0∞) (D : ℝ≥0∞)
    (H : ∀ᵐ x ∂Λ.fst,klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ →
      F x≤2*G x+D*klDiv (Λ.condKernel x) (stdGaussian X)) :
    (∫⁻ x,F x ∂Λ.fst) ≤ 2*(∫⁻ x,G x ∂Λ.fst)+D*ENNReal.ofReal
      ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  let K := fun x=>klDiv (Λ.condKernel x) (stdGaussian X)
  let E := klDiv Λ (Λ.fst.prod (stdGaussian X))
  have h := phase_conditional_entropy_eq Λ ν (stdGaussian X) hKL
  have hfin : E≠⊤ := h.2.1
  have hC : E=ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
    rw [←h.2.2,ENNReal.ofReal_toReal hfin]
  have hI : (∫⁻ x,K x ∂Λ.fst)=E := by
    have he := klDiv_compProd_right (μ:=Λ.fst) (κ:=Λ.condKernel) (η:=Kernel.const X (stdGaussian X))
    rw [Λ.disintegrate Λ.condKernel,Measure.compProd_const] at he
    simpa only [K,E,Kernel.const_apply] using he.symm
  have hKM : Measurable K := by simpa only [K,Kernel.const_apply] using Kernel.measurable_klDiv Λ.condKernel (Kernel.const X (stdGaussian X))
  calc
    _ ≤ ∫⁻ x,2*G x+D*K x ∂Λ.fst := lintegral_mono_ae (by
      filter_upwards [H,ae_lt_top hKM (hI.symm ▸ hfin)] with x hh hf
      exact hh hf.ne)
    _ = _ := by rw [lintegral_add_right (fun x=>2*G x) (g:=fun x=>D*K x) (measurable_const.mul hKM),lintegral_const_mul' _ G (by norm_num),
                    lintegral_const_mul D hKM,hI,hC]

theorem local_phase (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H) (j : Fin (size C.p C.H))
    {s p₀ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6)
    (B : X→M→C.Y→ℝ) (N : X→M→C.Y→C.Y) (hB : ∀x i,ContDiff ℝ 1 (B x i)) (hN : ∀x i,ContDiff ℝ 2 (N x i))
    (hSupport : ∀x i y,supported j (N x i y)) (D : ℝ≥0∞) (hD : D≠⊤) :
    (∀ᵐ x ∂Λ.fst, klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ →
      ∀ᵐ p ∂volume.restrict (Icc p₀ (p₀+1)),∀ᵐ θ ∂volume.restrict (Ioc (0:ℝ) 1),
      Controlled (Λ.condKernel x) p (full (gain p) (localRetained ζ j s θ))
        (tangent (gain p) (localRetained ζ j s θ) (localDirection ζ j s))
        (B x) (N x) (testCost C t u (Λ.condKernel x) x (localChart ζ j θ) s p D)) →
    (∫⁻ x,fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) (B x) (N x) p₀ ∂Λ.fst) ≤
      2*(∫⁻ x,zeroEnergy (Λ.condKernel x) (dir (start ζ j)) (amp (start ζ j) s) (B x) (N x) ∂Λ.fst)+
      (4*D)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro hm
  apply phase Λ ν hKL _ _ (4*D)
  filter_upwards [hm] with x hx
  intro hk
  exact local_price C ht u (Λ.condKernel x) hk x ζ j hs hp hmax (B x) (N x) (hB x) (hN x) (hSupport x) D hD (hx hk)

theorem initial_phase (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H)
    {s p₀ : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6)
    (B : X→M→C.Y→ℝ) (N : X→M→C.Y→C.Y) (hB : ∀x i,ContDiff ℝ 1 (B x i)) (hN : ∀x i,ContDiff ℝ 2 (N x i))
    (D : ℝ≥0∞) (hD : D≠⊤) :
    (∀ᵐ x ∂Λ.fst, klDiv (Λ.condKernel x) (stdGaussian X)≠⊤ →
      ∀ᵐ p ∂volume.restrict (Icc p₀ (p₀+1)),∀ᵐ θ ∂volume.restrict (Ioc 0 s),
      Controlled (Λ.condKernel x) p (full (gain p) (retained C.p C.H ζ θ))
        (tangent (gain p) (retained C.p C.H ζ θ) (bare C.p C.H ζ))
        (B x) (N x) (testCost C t u (Λ.condKernel x) x ζ θ p D)) →
    (∫⁻ x,fullEnergy (Λ.condKernel x) (dir ζ) (amp ζ s) (B x) (N x) p₀ ∂Λ.fst) ≤
      2*(∫⁻ x,zeroEnergy (Λ.condKernel x) (dir ζ) 0 (B x) (N x) ∂Λ.fst)+
      (ENNReal.ofReal (4*s^2)*D)*ENNReal.ofReal ((klDiv Λ (ν.prod (stdGaussian X))).toReal-(klDiv Λ.fst ν).toReal) := by
  intro hm
  apply phase Λ ν hKL _ _ (ENNReal.ofReal (4*s^2)*D)
  filter_upwards [hm] with x hx
  intro hk
  exact initial_price C ht u (Λ.condKernel x) hk x ζ hs hp hmax (B x) (N x) (hB x) (hN x) D hD (hx hk)
end
end ColdStartV13.VisitTerminalPhaseBudget
#print axioms ColdStartV13.VisitTerminalPhaseBudget.local_phase
#print axioms ColdStartV13.VisitTerminalPhaseBudget.initial_phase
