import ColdStartV13.VisitTerminalUnitBudget
import ColdStartV13.VisitTerminalPhysicalPath
import ColdStartV13.VisitTerminalBorelSource
namespace ColdStartV13.VisitTerminalNativeBudget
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
def testCost (C : Data d) (t : ℝ) (u : C.ClockChoice) (μ : Measure X) (x : X)
    (ζ : Reduction C.p C.H) (s p : ℝ) (D : ℝ≥0∞) :=
  D*∑j : C.Idx,rowCost C t u μ x ζ s p j

theorem uniform (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (hKL : klDiv μ (stdGaussian X)≠⊤) (x : X)
    (ζ : ℝ→Reduction C.p C.H) (s : ℝ→ℝ) (hs : ∀θ,s θ∈Icc (0:ℝ) (1/16))
    (hR : ∀i,Measurable (fun θ=>retained C.p C.H (ζ θ) (s θ) i))
    {p₀ a b : ℝ} (hp : 10≤p₀) (hmax : p₀≤endPoint C.L+6) (hab : a≤b)
    (v₀ v₁ : Fin (Total C.p C.H)→ℝ) (hv₀ : (∑i,v₀ i^2)=1) (hv₁ : (∑i,v₁ i^2)=1)
    {b₀ b₁ : ℝ} (hb₀ : b₀^2≤1/128) (hb₁ : b₁^2≤1/128) (e h : ℝ→ℝ→Fin (Total C.p C.H+1)→ℝ)
    (hpath : ∀p,10≤p→Path p a b v₀ v₁ b₀ b₁ (e p) (h p))
    (B : M→C.Y→ℝ) (N : M→C.Y→C.Y) (hB : ∀i,ContDiff ℝ 1 (B i)) (hN : ∀i,ContDiff ℝ 2 (N i))
    (hZero : b₀=0 ∨ ∀i x j,v₀ j=0 ∨ block (N i x) j=0) (D : ℝ≥0∞) (hD : D≠⊤) :
    let ν := volume.restrict (Icc p₀ (p₀+1))
    let ρ := volume.restrict (Ioc a b)
    (∀ᵐ p ∂ν,∀ᵐ θ ∂ρ,testCost C t u μ x (ζ θ) (s θ) p D≠⊤ →
       let β := precisionGain p
       let law := (sourceRetainedJoint μ (axis β (e p θ)) β).fst
       let F := fun y=>∑i,(material μ β (e p θ) (h p θ) (B i) (N i) y)^2
       Integrable F law ∧ ENNReal.ofReal (∫y,F y ∂law)≤testCost C t u μ x (ζ θ) (s θ) p D) →
    fullEnergy μ v₁ b₁ B N p₀ ≤ 2*zeroEnergy μ v₀ b₀ B N+
     ENNReal.ofReal (4*(b-a)^2)*D*klDiv μ (stdGaussian X) := by
  intro ν ρ hm
  let L := fun p θ=>testCost C t u μ x (ζ θ) (s θ) (max 10 p) D
  let G := klDiv μ (stdGaussian X)
  have hM : Measurable L.uncurry := by
    refine measurable_const.mul (Finset.measurable_sum _ (fun j _=>?_))
    exact scheduled C ht u (Kernel.const (ℝ×ℝ) μ) x (fun z=>ζ z.2) (fun z=>s z.2)
      (fun z=>max 10 z.1) (fun z=>hs z.2) (fun z=>le_max_left 10 z.1)
      (measurable_const.max measurable_fst) (fun i=>(hR i).comp measurable_snd) j
  have heq {p : ℝ} (h : p∈Icc p₀ (p₀+1)) (θ : ℝ) : L p θ=testCost C t u μ x (ζ θ) (s θ) p D := by
    simp only [L,max_eq_right (hp.trans h.1)]
  have hcoef := from_native_window μ hKL v₀ v₁ hv₀ hv₁ hb₀ hb₁ hp hab e h B N hB hN hZero L hM
    (fun _=>D*G) (by filter_upwards [ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hpp; exact hpath p (hp.trans hpp.1))
    (by filter_upwards [hm,ae_restrict_mem measurableSet_Icc (μ:=volume)] with p hmp hpp
        simpa only [heq hpp] using hmp) (ae_of_all _ (fun θ=>by
      calc
        (∫⁻p,L p θ ∂ν) = ∫⁻p,testCost C t u μ x (ζ θ) (s θ) p D ∂ν :=
          lintegral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun p hpp=>heq hpp θ))
        _ = D*(∫⁻p,∑j : C.Idx,rowCost C t u μ x (ζ θ) (s θ) p j ∂ν) := lintegral_const_mul' D _ hD
        _ ≤ _ := mul_le_mul_right (true_sum C ht u μ hKL x (ζ θ) (s θ) (hs θ) hp hmax) _))
  refine hcoef.trans_eq ?_
  have hba : 0≤b-a := sub_nonneg.mpr hab
  simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc]
  congr 1
  simp only [pow_two,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),ENNReal.ofReal_mul hba,G]
  ac_rfl
end
end ColdStartV13.VisitTerminalNativeBudget
#print axioms ColdStartV13.VisitTerminalNativeBudget.uniform
