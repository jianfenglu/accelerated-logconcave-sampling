import ColdStartV13.ComparisonEndpointKernels
import ColdStartV13.OUProjection
import ColdStartV13.VisitAdjointHilbertPair
import Mathlib.Probability.Kernel.Disintegration.Unique
import ColdStartV13.StandardAxiomAudit

/-! Signed upper/diagonal/zero rows use genuine conditional projections.
In particular their precision measurability does not require jointly selecting
smooth densities, conditional versions, or a common precision-null set. -/
namespace ColdStartV13.V0903QuantitativeSignedRead
open MeasureTheory ProbabilityTheory Real InnerProductSpace MeasurableSpace Set
open scoped MeasureTheory
noncomputable section
variable {A S E P:Type*} [mA:MeasurableSpace A] [mS:MeasurableSpace S] [MeasurableSpace P]
   [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def signed (μ:Measure A)(T:A→S)(U F:A→E):ℝ:=
  ∫z,inner ℝ (μ[U|mS.comap T] z) (μ[F|mS.comap T] z) ∂μ


/-- A varying original source and varying marks are allowed. The high
likelihood versions need not be jointly chosen: disintegrate the joint
read-and-mark kernel instead. -/
theorem jointly [CountableOrCountablyGenerated P S] (μ:Kernel P A)[IsMarkovKernel μ]
    (T:P×A→S)(mT:Measurable T)(F:P×A→E)(mF:Measurable F)(iF:∀p,Integrable (fun a=>F (p,a)) (μ p)):
    ∃H:P×S→E,Measurable H ∧ ∀p,(μ p)[(fun a=>F (p,a))|mS.comap (fun a=>T (p,a))]=ᵐ[μ p] (fun a=>H (p,T (p,a))):=by
  let g:=fun z:P×A=>(T z,F z)
  have mg:Measurable g:=mT.prodMk mF
  let κ:=ComparisonEndpointKernels.parameterMap μ g mg
  have eq(p:P):κ p=(μ p).map (fun a=>(T (p,a),F (p,a))):=rfl
  let H:=fun z:P×S=>∫v,v ∂Kernel.condKernel κ z
  have mH:StronglyMeasurable H:=stronglyMeasurable_id.integral_kernel
  refine ⟨H,mH.measurable,fun p=>?_⟩
  have mt:Measurable (fun a=>T (p,a)):=mT.comp measurable_prodMk_left
  have mf:Measurable (fun a=>F (p,a)):=mF.comp measurable_prodMk_left
  have hm:Kernel.fst κ p=(μ p).map (fun a=>T (p,a)):=by
    rw [Kernel.fst_apply,eq]
    exact Measure.fst_map_prodMk mt mf
  have hK:=Kernel.condKernel_apply_eq_condKernel κ p
  rw [hm] at hK
  have hk:=ae_of_ae_map mt.aemeasurable hK
  have congrK (u v:Measure (S×E))[IsFiniteMeasure u][IsFiniteMeasure v](e:u=v):u.condKernel=v.condKernel:=by subst v;rfl
  have e:(κ p).condKernel=condDistrib (fun a=>F (p,a)) (fun a=>T (p,a)) (μ p):=by
    rw [condDistrib];exact congrK _ _ (eq p)
  filter_upwards [condExp_ae_eq_integral_condDistrib' mt (iF p),hk] with a ha hb
  rw [ha,←e]
  change (∫y,y ∂(κ p).condKernel (T (p,a)))=∫y,y ∂Kernel.condKernel κ (p,T (p,a))
  rw [hb]

theorem varying [CountableOrCountablyGenerated P S] (μ:Kernel P A)[IsMarkovKernel μ]
    (T:P×A→S)(mT:Measurable T)(U F:P×A→E)(mU:Measurable U)(mF:Measurable F)
    (iU:∀p,Integrable (fun a=>U (p,a)) (μ p))(iF:∀p,Integrable (fun a=>F (p,a)) (μ p)):
    Measurable (fun p=>signed (μ p) (fun a=>T (p,a)) (fun a=>U (p,a)) (fun a=>F (p,a))):=by
  obtain ⟨u,mu,hu⟩:=jointly μ T mT U mU iU
  obtain ⟨f,mf,hf⟩:=jointly μ T mT F mF iF
  let g:=fun z:P×A=>inner ℝ (u (z.1,T z)) (f (z.1,T z))
  have mg:Measurable g:=(continuous_fst.inner continuous_snd :
    Continuous (fun w:E×E=>inner ℝ w.1 w.2)).measurable.comp
    ((mu.comp (measurable_fst.prodMk mT)).prodMk (mf.comp (measurable_fst.prodMk mT)))
  have e(p:P):signed (μ p) (fun a=>T (p,a)) (fun a=>U (p,a)) (fun a=>F (p,a))=∫a,g (p,a) ∂μ p:=by
    apply integral_congr_ae
    filter_upwards [hu p,hf p] with a ha hb
    dsimp only [g];rw [ha,hb]
  simp only [e]
  exact (mg.stronglyMeasurable.integral_kernel_prod_right' (κ:=μ)).measurable

theorem borel [CountableOrCountablyGenerated P S] (μ:Measure A)[IsProbabilityMeasure μ]
    (T:P×A→S)(mT:Measurable T)(U F:A→E)(mU:Measurable U)(mF:Measurable F)
    (iU:Integrable U μ)(iF:Integrable F μ):
    Measurable (fun p=>signed μ (fun a=>T (p,a)) U F):=by
  exact varying (Kernel.const P μ) T mT _ _ (mU.comp measurable_snd) (mF.comp measurable_snd)
    (fun _=>iU) (fun _=>iF)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Replace both chosen upper versions in *one signed pairing* simultaneously,
rather than identifying the two second moments separately. -/
theorem represented (μ:Measure A)[IsProbabilityMeasure μ](T:A→S)(mT:Measurable T)
    (U F:A→E)(u f:S→E)(mu:StronglyMeasurable u)(mf:StronglyMeasurable f)
    (hU:μ[U|mS.comap T]=ᵐ[μ] u ∘ T)(hF:μ[F|mS.comap T]=ᵐ[μ] f ∘ T):
    (∫v,inner ℝ (u v) (f v) ∂μ.map T)=signed μ T U F:=by
  rw [integral_map mT.aemeasurable (mu.inner mf).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [hU,hF] with a ha hb
  rw [ha,hb];rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem bounded (μ:Measure A)[IsProbabilityMeasure μ](T:A→S)(mT:Measurable T)
    (U F:A→E)(iU:MemLp U 2 μ)(iF:MemLp F 2 μ):
    |signed μ T U F|≤(∫a,‖U a‖^2 ∂μ)+(∫a,‖F a‖^2 ∂μ):=
by
  let t:=mS.comap T
  let : MeasurableSpace A:=mA
  have b:= (VisitAdjointHilbertPair.inner_pair_energy μ (μ[U|t]) (μ[F|t])
    (OUProjection.memLp_condExp mT.comap_le iU) (OUProjection.memLp_condExp mT.comap_le iF)).2
  have contraction(G:A→E)(ig:MemLp G 2 μ):(∫x,‖μ[G|t] x‖^2 ∂μ)≤∫x,‖G x‖^2 ∂μ:=
    sub_nonneg.mp ((OUProjection.integral_sq_norm_sub_condExp mT.comap_le ig) ▸ integral_nonneg fun _=>sq_nonneg _)
  let x:=∫v,‖μ[U|t] v‖^2 ∂μ
  let y:=∫v,‖μ[F|t] v‖^2 ∂μ
  have nx:0≤x:=integral_nonneg fun _=>sq_nonneg _
  have ny:0≤y:=integral_nonneg fun _=>sq_nonneg _
  have cs:sqrt x*sqrt y≤x+y:=by nlinarith only [sq_nonneg (sqrt x-sqrt y),Real.sq_sqrt nx,Real.sq_sqrt ny,nx,ny]
  exact b.trans (cs.trans (add_le_add (contraction U iU) (contraction F iF)))

end
end ColdStartV13.V0903QuantitativeSignedRead
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedRead.borel
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedRead.represented
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedRead.bounded
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedRead.varying
