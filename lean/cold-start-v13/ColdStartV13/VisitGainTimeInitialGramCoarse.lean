import ColdStartV13.VisitStackDiscreteCurvatureCap
import ColdStartV13.VisitMeanForceScoreBudget
import ColdStartV13.VisitMeanForcePressureGeometry

/-! Same-law crude cap for the native initial curvature bank. It is
used only in the actual length-density tail; it does not replace the
sharp survival payment by a dimension/trivial Fisher bound. -/
namespace ColdStartV13.VisitGainTimeInitialGramCoarse
open Set MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
open ColdStartV13.VisitMeanForceSourceWeak (rawLaw)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitMeanForcePressureGeometry (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.OuterTableColumns (bracketMeasure)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def coefficient (C : Data d) : ℝ := 21*C.q⁻¹^2*C.a

theorem point (C : Data d) (x w z : X) :
    initialGram C.frame (prior C) (x,w) z z≤coefficient C*‖z‖^2 := by
  have hA : 90≤C.A := by have := C.hA; omega
  exact VisitStackDiscreteCurvatureCap.scheduled_discrete_cap hA C.k16
    (show C.k=2^C.s from rfl) C.cut (Nat.zero_le C.k)
    C.hk C.pars.1 (C.hU.differentiable one_ne_zero) C.hsc C.hlip C.x₀ C.hmode
      C.frame DiscreteH.root (x,w) z

def cost (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) (x : X) (s p : ℝ) :=
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  ∫⁻ y, let v := z μ β (normalizedRead β e y)
    ENNReal.ofReal (initialGram C.frame (prior C)
      (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v) ∂rawLaw μ β e

theorem physical (C : Data d) (ζ : Reduction C.p C.H) (μ : Measure X) (x : X) (s p : ℝ) :
    cost C ζ μ x s p≤ENNReal.ofReal (coefficient C)*VisitMeanForceScoreBudget.cost C ζ μ s p := by
  let β := gain p
  let e := full β (retained C.p C.H ζ s)
  let K := ENNReal.ofReal (coefficient C)
  change _≤K*(∫⁻ y,ENNReal.ofReal (‖z μ β (normalizedRead β e y)‖^2) ∂rawLaw μ β e)
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro y
  let v := z μ β (normalizedRead β e y)
  have hC : 0≤coefficient C := by
    have := C.pars.1.le
    unfold coefficient
    positivity
  change ENNReal.ofReal (initialGram C.frame (prior C)
    (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v)≤
    ENNReal.ofReal (coefficient C)*ENNReal.ofReal (‖v‖^2)
  rw [←ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (point C x _ v)

theorem phase (C : Data d) (ζ : Reduction C.p C.H) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X)) ≠ ⊤) {s : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) :
    (∫⁻ x,∫⁻ p,cost C ζ (Λ.condKernel x) x s (max 10 p) ∂bracketMeasure C.L ∂Λ.fst)≤
      (ENNReal.ofReal (coefficient C)*ENNReal.ofReal (3*VisitCoefficientPrecisionCeiling.cap C))*
        Data.excess Λ ν := by
  let K := ENNReal.ofReal (coefficient C)
  let F := fun (x : X) p=>VisitMeanForceScoreBudget.cost C ζ (Λ.condKernel x) s (max 10 p)
  have hK : K≠⊤ := ENNReal.ofReal_ne_top
  calc
    _ ≤ ∫⁻ x,∫⁻ p,K*F x p ∂bracketMeasure C.L ∂Λ.fst :=
      lintegral_mono (fun x=>lintegral_mono (fun p=>physical C ζ (Λ.condKernel x) x s (max 10 p)))
    _ = K*(∫⁻ x,∫⁻ p,F x p ∂bracketMeasure C.L ∂Λ.fst) := by
      simp_rw [lintegral_const_mul' _ _ hK]
    _ ≤ _ := ((mul_le_mul' le_rfl (VisitMeanForceScoreBudget.phase C ζ Λ ν hKL hs))).trans_eq
      (mul_assoc _ _ _).symm

#print axioms point
#print axioms physical
#print axioms phase
end
end ColdStartV13.VisitGainTimeInitialGramCoarse

