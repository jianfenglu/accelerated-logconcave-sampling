import ColdStartV13.VisitTerminalActualHIntegration
namespace ColdStartV13.VisitTerminalGlobalObservedMark
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood (w num post)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
variable {Θ A E:Type*}[MeasurableSpace Θ][MeasurableSpace A][Nonempty A][StandardBorelSpace A]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

/-- Mark which depends on the actual observation (e.g. its Gaussian
log-kernel derivative) on one original law retaining the original side.
Neither its joint fourth nor its observation-dependent moments are
replaced by an independent conditional tape. -/
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](S:A→Θ)(mS:Measurable S)
    (R:A→E×E)(mR:Measurable R){b χ p h:ℝ}(hv:0<VisitTerminalRowLikelihood.var b χ p h)
    (F:E×A→ℝ)(mF:Measurable F):
    let γ:=stdGaussian E
    let ρ:=μ.prod γ
    let κ:=condDistrib id S μ
    let O:=fun z:A×E=>center b h (R z.1)+Real.sqrt (VisitTerminalRowLikelihood.var b χ p h) • z.2
    let G:=fun z:A×E=>(S z.1,O z)
    Integrable (fun z=>F (O z,z.1)) ρ →
    ρ[(fun z=>F (O z,z.1))|MeasurableSpace.comap G inferInstance]=ᵐ[ρ]
      (fun z=>post (κ (S z.1)) R b χ p h (O z) (fun a=>F (O z,a))) :=by
  intro γ ρ κ O G iF
  let π:=μ.map S
  let :IsProbabilityMeasure π:=(Measure.isProbabilityMeasure_map_iff mS.aemeasurable).2 inferInstance
  let :IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let k:=κ.prod (Kernel.const Θ γ)
  let law:=π ⊗ₘ k
  let H:=fun z:A×E=>(S z.1,z)
  let Q:=fun z:Θ×(A×E)=>(z.1,O z.2)
  let F₀:=fun z:Θ×(A×E)=>F (O z.2,z.2.1)
  let P:=fun q:Θ×E=>post (κ q.1) R b χ p h q.2 (fun a=>F (q.2,a))
  have oM:Measurable O:=by dsimp [O,center];fun_prop
  have qM:Measurable Q:=measurable_fst.prodMk (oM.comp measurable_snd)
  have fM:Measurable F₀:=mF.comp (((oM.prodMk measurable_fst)).comp measurable_snd)
  have hH:MeasurePreserving H ρ law:=VisitTerminalTrueSidePosterior.split μ S mS γ
  have fI:Integrable F₀ law:=(hH.integrable_comp fM.aestronglyMeasurable).1 iF
  let K:Kernel (Θ×E) A:=κ.comap Prod.fst measurable_fst
  have mW:Measurable (fun z:(Θ×E)×A=>w b χ p h (R z.2) z.1.2):=by
    unfold w VisitTerminalRowLikelihood.residual
    fun_prop
  have mG:Measurable (fun z:(Θ×E)×A=>F (z.1.2,z.2)):=mF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have mN:Measurable (fun z:Θ×E=>num (κ z.1) R b χ p h z.2 (fun _=>1)):=by
    simpa only [K,num,Kernel.comap_apply,mul_one] using
      (mW.stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
  have mP:Measurable P:=by
    have f:=((mW.mul mG).stronglyMeasurable.integral_kernel_prod_right' (κ:=K)).measurable
    have mf:Measurable (fun q:Θ×E=>num (κ q.1) R b χ p h q.2 (fun a=>F (q.2,a))):=by
      simpa only [num,K,Kernel.comap_apply,Pi.mul_apply] using f
    have e:P=(fun q:Θ×E=>num (κ q.1) R b χ p h q.2 (fun a=>F (q.2,a))) /
      (fun q:Θ×E=>num (κ q.1) R b χ p h q.2 (fun _=>1)):=rfl
    rw [e]
    exact mf.div mN
  have hK(s:Θ):k s=(κ s).prod γ:=by rw [Kernel.prod_apply,Kernel.const_apply]
  have hA:law[F₀|MeasurableSpace.comap Q inferInstance]=ᵐ[law]
      (fun z=>P (Q z)):=by
    apply VisitTerminalSideBayes.assemble π k F₀ fI (fun z=>O z.2) (oM.comp measurable_snd) P mP
    filter_upwards [(Measure.integrable_compProd_iff fI.aestronglyMeasurable).1 fI |>.1] with θ hθ
    rw [hK] at hθ ⊢
    exact VisitTerminalFullMarkedKernel.actual_post (κ θ) R mR hv F mF hθ
  exact (VisitTerminalTrueSidePosterior.back ρ law H hH Q qM F₀ fM fI).trans
    (hH.quasiMeasurePreserving.ae_eq_comp hA)
end
end ColdStartV13.VisitTerminalGlobalObservedMark
#print axioms ColdStartV13.VisitTerminalGlobalObservedMark.actual
