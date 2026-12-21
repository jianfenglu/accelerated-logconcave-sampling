import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903ClockShearVector
import ColdStartV13.OUProjection
import ColdStartV13.V0903ClockConditionalLoss
import ColdStartV13.VisitTerminalShearActualDensity
import ColdStartV13.VisitTerminalProjectedScoreEnergy
import ColdStartV13.VisitTerminalNativeGaussianReference

/-! Integrate the true conditional force discrepancy over the actual
retained (x,O₀) law. The loss is the integral of the fibre KL used
in the second-projection chain rule, not a uniform fibre estimate. -/
namespace ColdStartV13.V0903ClockShearPositionPrice
open Set MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace
open ColdStartV13.VisitTerminalShearReferenceLaw (potential)
open ColdStartV13.GibbsCurvature (gibbs)
open scoped ENNReal Gradient MeasureTheory ProbabilityTheory
noncomputable section
variable {E O:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
  [MeasurableSpace E][BorelSpace E][MeasurableSpace O]

theorem actual (μ:Measure (E×O))(K:Kernel (E×O) E)[IsMarkovKernel K]
    (J:E→ℝ)(hJ:ContDiff ℝ 1 J)(hcJ:ConvexOn ℝ univ J)
    (F:E→E){a:NNReal}(ha:0<a)(hF:LipschitzWith a F){c:ℝ}(hc:0<c)
    (u v:E×O→E)(mv:Measurable v)
    (hMom:∀ᵐ z ∂μ,MemLp (id:E→E) 2 (K z))
    (hu:∀ᵐ z ∂μ,u z=v z+((∫n,F (z.1-c • n) ∂K z)-
      (∫n,F (z.1-c • n) ∂gibbs (potential J c z.1)))):
    let D:=∫⁻ z,klDiv (K z) (gibbs (potential J c z.1)) ∂μ
    (∫⁻ z,ENNReal.ofReal (‖u z‖^2) ∂μ)≤
      2*(∫⁻z,ENNReal.ofReal (‖v z‖^2) ∂μ)+ENNReal.ofReal (4*((a:ℝ)*c)^2)*D:=by
  intro D
  rcases subsingleton_or_nontrivial E with sub | nt
  · let := sub
    have zu:u=(fun _=>0):=funext (fun _=>Subsingleton.elim _ _)
    simp [zu]
  let := nt
  let H:=fun z:E×O=>klDiv (K z) (gibbs (potential J c z.1))
  let t:=ENNReal.ofReal (4*((a:ℝ)*c)^2)
  have point:∀ᵐ z ∂μ,ENNReal.ofReal (‖u z‖^2)≤2*ENNReal.ofReal (‖v z‖^2)+t*H z:=by
    filter_upwards [hMom,hu] with z hm eq
    let W:=potential J c z.1
    have cw:ContDiff ℝ 1 W:=by
      unfold W potential
      exact (hJ.comp (contDiff_const.sub (contDiff_id.const_smul _))).add
        (contDiff_const.mul (contDiff_norm_sq ℝ))
    have sc:=ColdStartV13.VisitTerminalTwoProjectionGeometry.discarded_reference_curvature hcJ c z.1
    let : CompleteSpace E:=FiniteDimensional.complete ℝ E
    obtain ⟨n₀,h₀⟩:=ColdStartV13.ModerateComparisonMoment.exists_strongConvex_mode
      (cw.differentiable (by norm_num)) zero_lt_one sc
    have h:=VisitTerminalProjectedScoreEnergy.position_energy (K z) J hJ.continuous hcJ F ha hF hc z.1 n₀ h₀ hm (u z) (v z) eq
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] using h
  refine (lintegral_mono_ae point).trans_eq ?_
  rw [lintegral_add_left (f:=fun z:E×O=>(2:ℝ≥0∞)*ENNReal.ofReal (‖v z‖^2))
    (measurable_const.mul (mv.norm.pow_const 2).ennreal_ofReal) (fun z=>t*H z)]
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The exact strong Gibbs fibre is the regular conditional of the original
reference even after transporting to the (Y,(N,O)) ordering and shearing.
The observed momentum is left untouched. -/
theorem reference [NormedAddCommGroup O][NormedSpace ℝ O][BorelSpace O]
    (J:E→ℝ)(dj:ContDiff ℝ 1 J)(hcJ:ConvexOn ℝ univ J)
    (hi:Integrable (fun x=>Real.exp (-J x)) volume)(c:ℝ)
    (γ:Measure O)[IsProbabilityMeasure γ]:
    let R:=(gibbs J).prod ((stdGaussian E).prod γ)
    let T:=V0903ClockShearScoreRegression.retain (O:=O) c
    ∃L:Kernel (E×O) E,IsMarkovKernel L ∧ (∀x,L x=gibbs (potential J c x.1)) ∧
      R.map (fun z=>(T z,z.2.1))=(R.map T) ⊗ₘ L:=by
  intro R T
  let Q:=gibbs J
  let G:=stdGaussian E
  let r:=(Q.prod G).map (VisitTerminalShearReferenceLaw.shear c)
  let :IsProbabilityMeasure Q:=GibbsCurvature.gibbs_probability hi
  let M:=Prod.map (VisitTerminalShearReferenceLaw.shear (E:=E) c) (id:O→O)
  have mM:Measurable M:=(VisitTerminalShearReferenceLaw.shear c).measurable.prodMap measurable_id
  have eq:((Q.prod G).prod γ).map M=r.prod γ:=by
    exact (Measure.map_prod_map (Q.prod G) γ (VisitTerminalShearReferenceLaw.shear c).measurable
      (measurable_id : Measurable (id:O→O)) |>.symm.trans (by rw [Measure.map_id]))
  let S:=fun z:E×(E×O)=>(T z,z.2.1)
  have mS:Measurable S:=T.continuous.measurable.prodMk (measurable_fst.comp measurable_snd)
  have read: R.map S=(r.prod γ).map VisitTerminalShearReferenceObserved.read:=by
    unfold R
    rw [←(measurePreserving_prodAssoc Q G γ).map_eq,Measure.map_map mS MeasurableEquiv.prodAssoc.measurable,
      ←eq,Measure.map_map VisitTerminalShearReferenceObserved.read_measurable mM]
    rfl
  obtain ⟨L,kL,gL,law⟩:=VisitTerminalNativeGaussianReference.actual J dj hcJ hi c γ
  let :IsMarkovKernel L:=kL
  have total:=read.trans law
  have marg:=congrArg Measure.fst total
  rw [Measure.fst_compProd] at marg
  have mp:(R.map S).fst=R.map T:=Measure.map_map measurable_fst mS
  refine ⟨L,kL,gL,?_⟩
  rw [←mp,marg]
  exact total

/-- Pull the actual vector score identity back to the original tape.
The retained conditional score V may be given by its conditional
expectation on that tape; no measurable factorization of V through T
is required. KL remains the genuine discarded conditional D₂. -/
theorem source {A:Type*}[MeasurableSpace A](P:Measure A)(T:A→E×O)(mT:Measurable T)
    (K L:Kernel (E×O) E)[IsMarkovKernel K][IsMarkovKernel L]
    (J:E→ℝ)(hJ:ContDiff ℝ 1 J)(hcJ:ConvexOn ℝ univ J)
    (F:E→E){a:NNReal}(ha:0<a)(hF:LipschitzWith a F){c:ℝ}(hc:0<c)
    (ref:∀x,L x=gibbs (potential J c x.1))
    (u:E×O→E)(mu:Measurable u)(V:A→E)(mV:Measurable V)
    (hMom:∀ᵐ x ∂P.map T,MemLp (id:E→E) 2 (K x))
    (hu:∀ᵐ z ∂P,u (T z)=V z+((∫n,F ((T z).1-c • n) ∂K (T z))-
      (∫n,F ((T z).1-c • n) ∂L (T z)))):
    (∫⁻ x,ENNReal.ofReal (‖u x‖^2) ∂P.map T)≤
      2*(∫⁻z,ENNReal.ofReal (‖V z‖^2) ∂P)+
      ENNReal.ofReal (4*((a:ℝ)*c)^2)*(∫⁻x,klDiv (K x) (L x) ∂P.map T):=by
  rcases subsingleton_or_nontrivial E with sub|nt
  · let := sub
    have zu:u=(fun _=>0):=funext (fun _=>Subsingleton.elim _ _)
    simp [zu]
  let := nt
  let t:=ENNReal.ofReal (4*((a:ℝ)*c)^2)
  have mD:=Kernel.measurable_klDiv K L
  rw [lintegral_map ((mu.norm.pow_const 2).ennreal_ofReal) mT,lintegral_map mD mT]
  have h:∀ᵐ z ∂P,ENNReal.ofReal (‖u (T z)‖^2)≤2*ENNReal.ofReal (‖V z‖^2)+t*klDiv (K (T z)) (L (T z)):=by
    filter_upwards [ae_of_ae_map mT.aemeasurable hMom,hu] with z hm eq
    let W:=potential J c (T z).1
    have cw:ContDiff ℝ 1 W:=by
      unfold W potential
      exact (hJ.comp (contDiff_const.sub (contDiff_id.const_smul _))).add
        (contDiff_const.mul (contDiff_norm_sq ℝ))
    have sc:=VisitTerminalTwoProjectionGeometry.discarded_reference_curvature hcJ c (T z).1
    let :CompleteSpace E:=FiniteDimensional.complete ℝ E
    obtain ⟨n₀,h₀⟩:=ModerateComparisonMoment.exists_strongConvex_mode (cw.differentiable (by norm_num)) zero_lt_one sc
    rw [ref] at eq ⊢
    have p:=VisitTerminalProjectedScoreEnergy.position_energy (K (T z)) J hJ.continuous hcJ F ha hF hc (T z).1
      n₀ h₀ hm (u (T z)) (V z) eq
    simpa only [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_ofNat] using p
  refine (lintegral_mono_ae h).trans_eq ?_
  rw [lintegral_add_left (f:=fun z:A=>(2:ℝ≥0∞)*ENNReal.ofReal (‖V z‖^2))
    (measurable_const.mul (mV.norm.pow_const 2).ennreal_ofReal) (fun z=>t*klDiv (K (T z)) (L (T z)))]
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Integrating the actual sheared score costs only twice the lower
relative position energy and the intrinsic discarded-fibre KL. The
target kernel is the conditional distribution of this very source;
in particular no fibre-moment or score-regression premise is needed. -/
theorem paired [NormedAddCommGroup O][NormedSpace ℝ O][FiniteDimensional ℝ O][BorelSpace O]
    (m:Measure (E×(E×O)))[m.IsAddHaarMeasure](n:Measure (E×O))[n.IsAddHaarMeasure]
    (f F:E×(E×O)→ℝ)(g G:E×O→ℝ)(df:Differentiable ℝ f)(pf:∀z,0<f z)
    (dF:Differentiable ℝ F)(pF:∀z,0<F z)(dg:ContDiff ℝ 1 g)(pg:∀z,0<g z)
    (dG:ContDiff ℝ 1 G)(pG:∀z,0<G z)
    [IsProbabilityMeasure (RelativeDeBruijn.densityLaw m f)][IsProbabilityMeasure (RelativeDeBruijn.densityLaw m F)]
    (J:E→ℝ)(dj:ContDiff ℝ 1 J)(hcJ:ConvexOn ℝ univ J)
    (hi:Integrable (fun y=>Real.exp (-J y)) volume){a:NNReal}(ha:0<a)
    (lj:LipschitzWith a (gradient J)){c:ℝ}(hc:0<c)
    (H:E×O→ℝ)(pH:∀z,0<H z)(factor:∀x z,F (x,z)=H z*Real.exp (-J x))
    (γ:Measure O)[IsProbabilityMeasure γ]:
    let P:=RelativeDeBruijn.densityLaw m f
    let R:=RelativeDeBruijn.densityLaw m F
    let N:=RelativeDeBruijn.densityLaw n g
    let S:=RelativeDeBruijn.densityLaw n G
    let T:=V0903ClockShearScoreRegression.retain (O:=O) c
    let N₀:=fun z:E×(E×O)=>z.2.1
    let u:=V0903ClockShearVector.spatial g-V0903ClockShearVector.spatial G
    let w:=fun z:E×(E×O)=> -gradient J z.1
    let U:=V0903ClockShearVector.spatial f-w
    R=(gibbs J).prod ((stdGaussian E).prod γ) → P.map T=N → R.map T=S →
    Integrable w P → Integrable w R → MemLp U 2 P → MemLp N₀ 2 P → klDiv P R≠⊤ →
    Integrable (V0903ClockShearVector.spatial g) N → Integrable (V0903ClockShearVector.spatial G) S →
    (∫⁻x,ENNReal.ofReal (‖u x‖^2) ∂N)≤
      2*(∫⁻z,ENNReal.ofReal (‖U z‖^2) ∂P)+
      ENNReal.ofReal (4*((a:ℝ)*c)^2)*ENNReal.ofReal ((klDiv P R).toReal-(klDiv N S).toReal):=by
  intro P R N S T N₀ u w U rP lP lR iw iwR iU iN finite ig iG
  let K:=condDistrib N₀ T P
  let : CompleteSpace E:=FiniteDimensional.complete ℝ E
  let V:=P[U|MeasurableSpace.comap T inferInstance]
  have mt:=T.continuous.measurable
  have mn:Measurable N₀:=measurable_fst.comp measurable_snd
  have mV:Measurable V:=(stronglyMeasurable_condExp.mono mt.comap_le).measurable
  have msp (g:E×O→ℝ):Measurable (V0903ClockShearVector.spatial g):=
    (toDual ℝ E).symm.continuous.measurable.comp
      (((ContinuousLinearMap.compL ℝ E (E×O) ℝ).flip (ContinuousLinearMap.inl ℝ E O)).continuous.measurable.comp
        (measurable_fderiv ℝ _))
  have mu:Measurable u:=(msp g).sub (msp G)
  have iA:Integrable (V0903ClockShearVector.spatial f) P:=by
    have e:U+w=V0903ClockShearVector.spatial f:=sub_add_cancel _ _
    exact e ▸ (iU.integrable (by norm_num)).add iw
  have joint:P.map (fun z=>(T z,N₀ z))=P.map T ⊗ₘ K:=
    (compProd_map_condDistrib mt.aemeasurable mn.aemeasurable).symm
  obtain ⟨L,ml,eL,kL⟩:=reference J dj hcJ hi c γ
  let :IsMarkovKernel L:=ml
  rw [←rP] at kL
  have hu:=V0903ClockShearVector.actual m n f F g G df pf dF pF dg pg dG pG c J dj H pH factor K L
    lP lR joint kL iA iw ig iwR iG
  have hm:∀ᵐ z ∂P.map T,MemLp (id:E→E) 2 (K z):=by
    let B:=E×O
    have it:Integrable (fun z:B×E=>‖z.2‖^2) (P.map T ⊗ₘ K):=by
      rw [←joint]
      exact (integrable_map_measure (measurable_snd.norm.pow_const 2).aestronglyMeasurable
        (mt.prodMk mn).aemeasurable).2 (iN.integrable_norm_pow' (p:=2))
    filter_upwards [((Measure.integrable_compProd_iff it.aestronglyMeasurable).1 it).1] with z hz
    exact (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2 hz
  have hh:=source P T mt K L J dj hcJ (fun y=> -gradient J y) ha lj.neg hc eL u mu V mV hm hu
  have ip:=OUProjection.memLp_condExp mt.comap_le iU
  have cost:(∫⁻z,ENNReal.ofReal (‖V z‖^2) ∂P)≤∫⁻z,ENNReal.ofReal (‖U z‖^2) ∂P:=by
    rw [←ofReal_integral_eq_lintegral_ofReal (ip.integrable_norm_pow' (p:=2)) (ae_of_all P (fun _=>sq_nonneg _)),
      ←ofReal_integral_eq_lintegral_ofReal (iU.integrable_norm_pow' (p:=2)) (ae_of_all P (fun _=>sq_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    have h:=OUProjection.integral_sq_norm_sub_condExp mt.comap_le iU
    exact sub_nonneg.mp (h ▸ integral_nonneg (fun _=>sq_nonneg _))
  let M:=VisitTerminalShearActualDensity.move (E:=E) (O:=O) c
  have kj:P.map M=P.map T ⊗ₘ K:=joint
  have kr:R.map M=R.map T ⊗ₘ L:=kL
  have loss:=V0903ClockConditionalLoss.actual P R M T mt K L kj kr finite
  rw [loss,lP,lR] at hh
  exact hh.trans (by gcongr)

end
end ColdStartV13.V0903ClockShearPositionPrice
#assert_standard_axioms ColdStartV13.V0903ClockShearPositionPrice.actual

#assert_standard_axioms ColdStartV13.V0903ClockShearPositionPrice.source

#assert_standard_axioms ColdStartV13.V0903ClockShearPositionPrice.paired
