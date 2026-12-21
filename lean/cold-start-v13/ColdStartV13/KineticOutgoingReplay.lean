import ColdStartV13.StandardAxiomAudit
import ColdStartV13.KineticVariance
import ColdStartV13.KineticRefreshCurrent
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The outgoing noisy current depends only on its true endpoint joint law. -/
namespace ColdStartV13.KineticOutgoingReplay
open MeasureTheory ProbabilityTheory Filter InnerProductSpace
open ColdStartV13.KineticVariance
open scoped ENNReal ProbabilityTheory MeasureTheory RealInnerProductSpace
noncomputable section
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Draw the moved Z endpoint, then refresh momentum with an independent
Gaussian. When the physical W is the exact shear difference (Z−B)/b,
this current is the same for any realization of the actual joint law.
This allows the manuscript's two independent position noises to be
collapsed before the entropy comparison, without changing Q₊. -/
theorem outgoing_current_of_endpoint_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z B W : Ω→E} (hZ : Measurable Z) (hB : Measurable B)
    {b : ℝ} (hb : 0 < b) (hShear : ∀ z, Z z-B z = b • W z)
    (C : Kernel E E) [IsMarkovKernel C] (ξ : ℝ) :
    let M := μ ⊗ₘ C.comap Z hZ
    let Q := μ.map (fun z => (Z z,B z))
    let T := Q ⊗ₘ C.comap (Prod.fst : E×E→E) measurable_fst
    (∫ z : (Ω×E)×E, inner ℝ (Z z.1.1-z.1.2)
      (refresh ξ • (W z.1.1+Real.sqrt ξ • z.2)) ∂(M.prod (stdGaussian E))) =
      (∫ z : ((E×E)×E)×E, inner ℝ (z.1.1.1-z.1.2)
        (refresh ξ • (b⁻¹ • (z.1.1.1-z.1.1.2)+Real.sqrt ξ • z.2))
        ∂(T.prod (stdGaussian E))) := by
  dsimp only
  let M := μ ⊗ₘ C.comap Z hZ
  let H := fun z => (Z z,B z)
  let Q := μ.map H
  let T := Q ⊗ₘ C.comap (Prod.fst : E×E→E) measurable_fst
  let S := fun z : Ω×E => (H z.1,z.2)
  have hH : Measurable H := hZ.prodMk hB
  have hS : Measurable S := (hH.comp measurable_fst).prodMk measurable_snd
  have hM : M.map S = T := by
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf hS]
    change (∫⁻ z, (f ∘ S) z ∂M) = _
    rw [Measure.lintegral_compProd (hf.comp hS),Measure.lintegral_compProd hf,
      lintegral_map (hf.lintegral_kernel_prod_right' (κ:=C.comap (Prod.fst : E×E→E) measurable_fst)) hH]
    rfl
  have hP : (M.prod (stdGaussian E)).map (Prod.map S id) = T.prod (stdGaussian E) := by
    rw [← hM]
    simpa only [Measure.map_id] using
      (Measure.map_prod_map M (stdGaussian E) hS measurable_id).symm
  let F := fun z : ((E×E)×E)×E => inner ℝ (z.1.1.1-z.1.2)
        (refresh ξ • (b⁻¹ • (z.1.1.1-z.1.1.2)+Real.sqrt ξ • z.2))
  have hF : Measurable F := by unfold F; fun_prop
  change _ = ∫ z, F z ∂(T.prod (stdGaussian E))
  rw [← hP,integral_map (hS.prodMap measurable_id).aemeasurable hF.aestronglyMeasurable]
  apply integral_congr_ae (Eventually.of_forall fun z => ?_)
  change inner ℝ (Z z.1.1-z.1.2) (refresh ξ • (W z.1.1+Real.sqrt ξ • z.2)) =
      inner ℝ (Z z.1.1-z.1.2) (refresh ξ • (b⁻¹ • (Z z.1.1-B z.1.1)+Real.sqrt ξ • z.2))
  rw [hShear,smul_smul,inv_mul_cancel₀ hb.ne',one_smul]

end
end ColdStartV13.KineticOutgoingReplay

#print axioms ColdStartV13.KineticOutgoingReplay.outgoing_current_of_endpoint_law

#assert_standard_axioms ColdStartV13.KineticOutgoingReplay.outgoing_current_of_endpoint_law
