import ColdStartV13.VisitTerminalConditionalRMS
import Mathlib.Probability.Kernel.CondDistrib
namespace ColdStartV13.VisitTerminalProjectedLaw
open MeasureTheory ProbabilityTheory
noncomputable section
variable {A D S E : Type*} [MeasurableSpace A] [MeasurableSpace D] [mS : MeasurableSpace S]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E]
 [BorelSpace E] [SecondCountableTopology E]
def cost (μ : Measure A) (T : A→S) (F : A→E) := ∫ a,‖μ[F | mS.comap T] a‖^2 ∂μ
theorem formula (μ : Measure A) [IsFiniteMeasure μ] (T : A→S) (F : A→E) (hT : Measurable T)
    (hF : Integrable F μ) :
    cost μ T F = ∫ s, ‖∫ y, y ∂(μ.map (fun a=>(T a,F a))).condKernel s‖^2 ∂μ.map T := by
  let K := condDistrib F T μ
  have hK : K=(μ.map (fun a=>(T a,F a))).condKernel := by rw [show K=condDistrib F T μ from rfl,condDistrib]
  let Q := fun s=>∫ y,y ∂K s
  have hQ : StronglyMeasurable Q := stronglyMeasurable_id.integral_kernel
  have ht := condExp_ae_eq_integral_condDistrib' hT hF
  unfold cost
  rw [←hK]
  change _=∫ s, ‖Q s‖^2 ∂μ.map T
  rw [integral_map (f:=fun s=>‖Q s‖^2) hT.aemeasurable ((hQ.norm.pow 2).aestronglyMeasurable)]
  exact integral_congr_ae (ht.mono (fun _ h=>congrArg (fun v:E=>‖v‖^2) h))
/-- The squared norm of the actual conditional mean depends only on the joint law,
even when the two observations live on different physical tapes. -/
theorem same (μ : Measure A) (ν : Measure D) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (T : A→S) (R : D→S) (F : A→E) (G : D→E) (hT : Measurable T) (hR : Measurable R)
    (hF : Integrable F μ) (hG : Integrable G ν)
    (hjoint : μ.map (fun a=>(T a,F a)) = ν.map (fun d=>(R d,G d))) :
    cost μ T F=cost ν R G := by
  have hmar : μ.map T=ν.map R := by
    rw [←Measure.fst_map_prodMk₀ hT.aemeasurable hF.aestronglyMeasurable.aemeasurable,
      ←Measure.fst_map_prodMk₀ hR.aemeasurable hG.aestronglyMeasurable.aemeasurable,hjoint]
  have Kcon (u v : Measure (S×E)) [IsFiniteMeasure u] [IsFiniteMeasure v] (h : u=v) : u.condKernel=v.condKernel := by subst v; rfl
  rw [formula μ T F hT hF, formula ν R G hR hG,Kcon _ _ hjoint,hmar]
end
end ColdStartV13.VisitTerminalProjectedLaw
#print axioms ColdStartV13.VisitTerminalProjectedLaw.same
