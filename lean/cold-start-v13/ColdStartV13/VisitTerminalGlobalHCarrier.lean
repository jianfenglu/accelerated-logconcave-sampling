import ColdStartV13.VisitTerminalGlobalObservedMark
namespace ColdStartV13.VisitTerminalGlobalHCarrier
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood
open ColdStartV13.VisitTerminalMarkedBayes (center)
open scoped ProbabilityTheory MeasureTheory ENNReal
noncomputable section
set_option maxHeartbeats 780000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- Literal fixed-(Y,N) Gaussian derivative carrier on the *unconditioned*
tape. Its L¹ estimate uses the single global L⁴ moments and a uniform
Gaussian row score, independently of which side or row sigma-field is read. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R){b χ p h:ℝ}(hv:0<var b χ p h)
    (U Z F:A→ℝ)(mU:Measurable U)(mZ:Measurable Z)(mF:Measurable F)
    (iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ):
    let law:=μ.prod (stdGaussian E)
    let κ:=condDistrib id S μ
    let O:=fun z:A×E=>center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let M:VisitTerminalHUniform.Info (A×E):=⟨MeasurableSpace.comap (fun z=>(S z.1,O z)) inferInstance⟩
    let T:=fun z:A×E=>score b χ p h (R z.1) (O z)
    let c:=-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h)
    MemLp T 2 law →
    (fun z=>VisitTerminalPairVariation.price (κ (S z.1)) R b χ p h (O z) U Z F) =ᵐ[law]
      VisitTerminalHUniform.price law M (U ∘ Prod.fst) (Z ∘ Prod.fst) (F ∘ Prod.fst) T c h :=by
  intro law κ O M T c iT
  let raw:=fun J:A→ℝ=>J ∘ (Prod.fst:A×E→A)
  let C:=fun G:A×E→ℝ=>law[G|M.obs]
  have mT:Measurable (fun z:E×A=>score b χ p h (R z.2) z.1):=by
    unfold score VisitTerminalRowLikelihood.residual
    fun_prop
  have h1(J:A→ℝ)(mJ:Measurable J)(iJ:MemLp J 2 μ):
      C (raw J)=ᵐ[law] (fun z=>post (κ (S z.1)) R b χ p h (O z) J):=
    VisitTerminalTrueSidePosterior.original μ S mS R mR J mJ (iJ.integrable (by norm_num)) hv
  have h2(J:A→ℝ)(mJ:Measurable J)(iJ:MemLp J 2 μ):
      C (fun z=>raw J z*T z)=ᵐ[law] (fun z=>post (κ (S z.1)) R b χ p h (O z)
        (fun a=>J a*score b χ p h (R a) (O z))):=
    VisitTerminalGlobalObservedMark.actual μ S mS R mR hv (fun z:E×A=>J z.2*score b χ p h (R z.2) z.1)
      ((mJ.comp measurable_snd).mul mT) (memLp_one_iff_integrable.mp ((iJ.comp_fst _).mul iT))
  have hq:C T=ᵐ[law] (fun z=>post (κ (S z.1)) R b χ p h (O z) (fun a=>score b χ p h (R a) (O z))):=
    VisitTerminalGlobalObservedMark.actual μ S mS R mR hv _ mT (iT.integrable (by norm_num))
  filter_upwards [h1 U mU iU,h1 Z mZ iZ,h1 F mF iF,h2 U mU iU,h2 Z mZ iZ,h2 F mF iF,hq]
    with x u₁ z₁ f₁ u₂ z₂ f₂ q₁
  dsimp only [VisitTerminalPairVariation.price,VisitTerminalHUniform.price,VisitTerminalHUniform.bil,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  dsimp only [C,raw] at u₁ z₁ f₁ u₂ z₂ f₂ q₁
  rw [u₁,z₁,f₁,u₂,z₂,f₂,q₁]
  dsimp [c]
  ring
end
end ColdStartV13.VisitTerminalGlobalHCarrier
#print axioms ColdStartV13.VisitTerminalGlobalHCarrier.actual
