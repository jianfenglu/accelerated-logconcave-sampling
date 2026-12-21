import ColdStartV13.VisitHardAssocProjection
import ColdStartV13.VisitGeneralActualEasyRead
namespace ColdStartV13.VisitGeneralHardRawProjection
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitHardSourceWindow ColdStartV13.VisitPositionClockMarker
open ColdStartV13.VisitRetainedOUProjection ColdStartV13.VisitDerivativeBump
open ColdStartV13.VisitMomentumClock ColdStartV13.OUGradientBudget
open scoped MeasureTheory ProbabilityTheory ENNReal
noncomputable section
variable {D₀ D₁ B E : Type*} [MeasurableSpace D₀] [MeasurableSpace D₁] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

variable {I K : Type*} [Fintype I] [DecidableEq I] [Fintype K]
local notation "X" => V I
local notation "Y" => V K
local notation "S" => (X×X)
local notation "Γ" => stdGaussian X

open ColdStartV13.VisitHardAssocProjection
omit [DecidableEq I] in
theorem raw_projection (ν : Measure X) [IsProbabilityMeasure ν] (κ : Kernel X X) [IsMarkovKernel κ]
    {a : ℝ} (t : ℝ→ℝ) (χ : ℝ→ℝ) (hχ : ∀p, χ p≤1)
    (F : S→Y) (f : ℝ→S→Y) (hf : VisitGeneralActualEasyRead.ProjectedMark ν κ a t F f)
    (hL : ∀p∈Icc a (a+1), Continuous (f p)) :
    let μ := ν ⊗ₘ κ
    let raw := μ.prod Γ
    let read := fun p (z : S×X) => (z.1.1,OUGradientBudget.observedPair (t p) (z.1.2,z.2))
    ∀ᵐ p ∂bumpLaw a χ, raw[fun z : S×X => F z.1 | (inferInstance : MeasurableSpace S).comap (read p)]
      =ᵐ[raw] fun z => f p (read p z) := by
  intro μ raw read
  let η := ν ⊗ₘ κ.prod (Kernel.const X Γ)
  let e : (S×X) ≃ᵐ X×S := MeasurableEquiv.prodAssoc
  have hE := product_assoc ν κ
  have hFi : Integrable (fun z : X×S => F (z.1,z.2.1)) η :=
    (hE.integrable_comp_emb e.measurableEmbedding).1
      ((hf.highL2.integrable (by norm_num)).comp_fst Γ)
  have hCE := ae_mono (VisitHardSignedPrice.sign_weight_le a χ hχ) hf.condExp
  filter_upwards [hCE,bumpLaw_supported a χ] with p hp hs
  let Z := fun z : X×S => (z.1,observedPair (t p) z.2)
  have hm : Measurable Z := by unfold Z observedPair; fun_prop
  exact pull_projection raw η e hE Z hm (fun z : X×S => F (z.1,z.2.1)) hFi (f p)
    (hL p hs).stronglyMeasurable hp
end
end ColdStartV13.VisitGeneralHardRawProjection
#print axioms ColdStartV13.VisitGeneralHardRawProjection.raw_projection
