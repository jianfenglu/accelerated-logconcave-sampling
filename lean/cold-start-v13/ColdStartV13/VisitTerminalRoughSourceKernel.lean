import ColdStartV13.VisitImpulseLocalRawMoments
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

namespace ColdStartV13.VisitTerminalRoughSourceKernel
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitRankOneGaussian (replaceProjection)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.RetainedWarmLikelihood
open scoped ENNReal ProbabilityTheory
noncomputable section
variable {α : Type*} [MeasurableSpace α] {d m : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace m d

private def mix (β:ℝ) (z:X×X) : X :=
  β • z.1+Real.sqrt (1-β^2) • z.2
private def fill (β:ℝ) (e:Fin m→ℝ) (z:X×A) : A :=
  replaceProjection (axis β e) z.1 z.2
private theorem mix_m (β:ℝ) : Measurable (mix (d:=d) β) := by unfold mix; fun_prop
private theorem fill_m (β:ℝ) (e:Fin m→ℝ) : Measurable (fill (d:=d) β e) := by
  unfold fill replaceProjection
  fun_prop

/-- A measurable representative of the exact original raw source array
at any conditional input, with the original rank-one retained direction. -/
def source (κ:Kernel α X) (β:ℝ) (e:Fin m→ℝ) : Kernel α A :=
  (((κ ×ₖ Kernel.const α (stdGaussian X)).map (mix β)) ×ₖ
    Kernel.const α (stdGaussian A)).map (fill β e)

instance sourceFinite (κ:Kernel α X) [IsSFiniteKernel κ] (β:ℝ) (e:Fin m→ℝ) :
    IsSFiniteKernel (source κ β e) := by
  unfold source
  infer_instance

theorem apply_source (κ:Kernel α X) [IsMarkovKernel κ] (β:ℝ) (e:Fin m→ℝ) (x:α) :
    source κ β e x=(sourceRetainedJoint (κ x) (axis β e) β).fst := by
  rw [VisitImpulseLocalRawMoments.source_map]
  unfold source
  rw [Kernel.map_apply _ (fill_m β e),Kernel.prod_apply,Kernel.const_apply,
    Kernel.map_apply _ (mix_m β),Kernel.prod_apply,Kernel.const_apply]
  rfl

/-- The exact ENNReal disintegration identity determines one joint law,
allowing almost-everywhere physical score equalities to be pulled back
before using the scalar coefficient estimates. No continuity of the
conditionally defined raw score is assumed. -/
theorem law {S : Type*} [MeasurableSpace S] (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (β:ℝ)(e:Fin m→ℝ)(T:X×A→S)(hT:Measurable T)(Γ:Measure S)
    (integralLaw:∀(J:S→ℝ≥0∞),Measurable J →
      (∫⁻ z,J z ∂Γ)=∫⁻ x,∫⁻ y,J (T (x,y))
        ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst ∂Λ.fst) :
    Γ=(Λ.fst ⊗ₘ source Λ.condKernel β e).map T := by
  refine Measure.ext_of_lintegral _ (fun J hJ=>?_ )
  rw [lintegral_map hJ hT,
    Measure.lintegral_compProd (f:=fun z:X×A=>J (T z)) (hJ.comp hT)]
  simpa only [apply_source] using integralLaw J hJ

theorem ae_pull {S : Type*} [MeasurableSpace S] (Λ:Measure (X×X)) [IsProbabilityMeasure Λ]
    (β:ℝ)(e:Fin m→ℝ)(T:X×A→S)(hT:Measurable T)(Γ:Measure S)
    (hΓ:Γ=(Λ.fst ⊗ₘ source Λ.condKernel β e).map T)
    (P:S→Prop)(mP:MeasurableSet {z|P z})(hP:∀ᵐ z ∂Γ,P z) :
    ∀ᵐ x ∂Λ.fst, ∀ᵐ y ∂(sourceRetainedJoint (Λ.condKernel x) (axis β e) β).fst, P (T (x,y)) := by
  rw [hΓ] at hP
  have hh := (ae_map_iff hT.aemeasurable mP).mp hP
  simpa only [apply_source] using Measure.ae_ae_of_ae_compProd hh
end
end ColdStartV13.VisitTerminalRoughSourceKernel
#print axioms ColdStartV13.VisitTerminalRoughSourceKernel.apply_source
#print axioms ColdStartV13.VisitTerminalRoughSourceKernel.law
#print axioms ColdStartV13.VisitTerminalRoughSourceKernel.ae_pull

