import ColdStartV13.VisitTerminalNativeUpperScores
import ColdStartV13.StandardAxiomAudit

/-! The post-shear spatial score is computed by testing the true linear
read, not by assuming a differentiable conditional density or
differentiating its normalization under the integral. -/
namespace ColdStartV13.V0903ClockShearScoreRegression
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn (densityLaw)
noncomputable section
variable {E O:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
  [MeasurableSpace E][BorelSpace E][NormedAddCommGroup O][NormedSpace ℝ O]
  [FiniteDimensional ℝ O][MeasurableSpace O][BorelSpace O]
local notation "A" => E×(E×O)
local notation "B" => E×O

def retain (c:ℝ):A→L[ℝ]B:=
  ((ContinuousLinearMap.fst ℝ E (E×O))+c •
    ((ContinuousLinearMap.fst ℝ E O).comp (ContinuousLinearMap.snd ℝ E (E×O)))).prod
    ((ContinuousLinearMap.snd ℝ E O).comp (ContinuousLinearMap.snd ℝ E (E×O)))

theorem actual (m:Measure A)[m.IsAddHaarMeasure](n:Measure B)[n.IsAddHaarMeasure]
    (f:A→ℝ)(g:B→ℝ)
    (df:Differentiable ℝ f)(pf:∀x,0<f x)(dg:ContDiff ℝ 1 g)(pg:∀x,0<g x)
    [IsProbabilityMeasure (densityLaw m f)](c:ℝ)(q:E)(W:E→ℝ)(V:E→ℝ):
    let P:=densityLaw m f
    let N:=densityLaw n g
    let T:=retain (O:=O) c
    let a:=fun z:A=>fderiv ℝ (Real.log ∘ f) z (q,0,0)
    let b:=fun x:B=>fderiv ℝ (Real.log ∘ g) x (q,0)
    let F:=fun z:A=>W z.1
    let U:=fun z=>a z+F z
    let u:=fun x:B=>b x+V x.1
    P.map T=N → Integrable a P → Integrable b N → Integrable F P →
    (u ∘ T)=ᵐ[P] fun y=>P[U|MeasurableSpace.comap T inferInstance] y+
      V (T y).1-P[F|MeasurableSpace.comap T inferInstance] y:=by
  intro P N T a b F U u law ia ib iF
  have et:T ((q,0,0):A)=(q,0):=by simp [T,retain]
  have ab:=VisitTerminalUpperScoreRegression.true_score m n f g df pf (dg.differentiable (by norm_num)) pg T law
    ((q,0,0):A) (fun _=>0) measurable_const a b (by
      exact (((dg.log (fun x=>(pg x).ne')).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)
    (fun z=>by simp [a]) (fun x=>by simp [b,et]) ia ib (by simp)
  have hu:=condExp_add (m:=MeasurableSpace.comap T inferInstance) ia iF
  filter_upwards [ab,hu] with y hy hz
  change P[a|MeasurableSpace.comap T inferInstance] y=b (T y) at hy
  change P[U|MeasurableSpace.comap T inferInstance] y=
    P[a|MeasurableSpace.comap T inferInstance] y+P[F|MeasurableSpace.comap T inferInstance] y at hz
  change b (T y)+V (T y).1=_
  rw [hz,hy]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The old/new Gibbs-Gaussian reference contributes the physical
force with its actual sign; its Gaussian and partition factors do not
depend on the tested position coordinate. -/
theorem reference {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
    (R:E×V→ℝ)(dR:Differentiable ℝ R)(pR:∀x,0<R x)
    (J:E→ℝ)(dJ:Differentiable ℝ J)(H:V→ℝ)(pH:∀z,0<H z)
    (prod:∀x z,R (x,z)=H z*Real.exp (-J x))(x q:E)(z:V):
    fderiv ℝ (Real.log ∘ R) (x,z) (q,0)= -fderiv ℝ J x q:=by
  have dr:HasFDerivAt (Real.log ∘ R) (fderiv ℝ (Real.log ∘ R) (x,z)) (x,z):=
    ((dR.log (fun y=>(pR y).ne')) (x,z)).hasFDerivAt
  have a:=dr.comp x (hasFDerivAt_prodMk_left (𝕜:=ℝ) x z)
  have b:=((dJ x).hasFDerivAt.neg).const_add (Real.log (H z))
  have h:(Real.log ∘ R) ∘ (fun y:E=>(y,z))=(fun y=>Real.log (H z)+(-J y)):=by
    funext w
    change Real.log (R (w,z))=_
    rw [prod,Real.log_mul (pH z).ne' (Real.exp_pos _).ne',Real.log_exp]
  rw [h] at a
  exact DFunLike.congr_fun (a.unique b) q

/-- Relative post-shear position score with both actual and reference
conditional means on their own genuine projected laws. Positivity makes
the reference score regression valid on the actual source tape as well. -/
theorem both (m:Measure A)[m.IsAddHaarMeasure](n:Measure B)[n.IsAddHaarMeasure]
    (f F:A→ℝ)(g G:B→ℝ)(df:Differentiable ℝ f)(pf:∀x,0<f x)
    (dF:Differentiable ℝ F)(pF:∀x,0<F x)(dg:ContDiff ℝ 1 g)(pg:∀x,0<g x)
    (dG:ContDiff ℝ 1 G)(pG:∀x,0<G x)
    [IsProbabilityMeasure (densityLaw m f)][IsProbabilityMeasure (densityLaw m F)](c:ℝ)(q:E):
    let P:=densityLaw m f
    let R:=densityLaw m F
    let N:=densityLaw n g
    let S:=densityLaw n G
    let T:=retain (O:=O) c
    let d:=((q,0,0):A)
    let e:=((q,0):B)
    let a:=fun z:A=>fderiv ℝ (Real.log ∘ f) z d
    let b:=fun x:B=>fderiv ℝ (Real.log ∘ g) x e
    let A₀:=fun z:A=>fderiv ℝ (Real.log ∘ F) z d
    let B₀:=fun x:B=>fderiv ℝ (Real.log ∘ G) x e
    P.map T=N → R.map T=S →
    Integrable a P → Integrable A₀ P → Integrable b N → Integrable A₀ R → Integrable B₀ S →
    (fun z=>b (T z)-B₀ (T z))=ᵐ[P] fun z=>P[a-A₀|MeasurableSpace.comap T inferInstance] z+P[A₀|MeasurableSpace.comap T inferInstance] z-R[A₀|MeasurableSpace.comap T inferInstance] z:=by
  intro P R N S T d e a b A₀ B₀ lP lR ia iA ib ir iB
  have et:T d=e:=by simp [T,d,e,retain]
  have p:=VisitTerminalUpperScoreRegression.true_score m n f g df pf (dg.differentiable (by norm_num)) pg T lP
    d (fun _=>0) measurable_const a b
    (((dg.log (fun x=>(pg x).ne')).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
    (fun z=>by simp [a]) (fun z=>by simp [b,et]) ia ib (by simp)
  have r:=VisitTerminalUpperScoreRegression.true_score m n F G dF pF (dG.differentiable (by norm_num)) pG T lR
    d (fun _=>0) measurable_const A₀ B₀
    (((dG.log (fun x=>(pG x).ne')).continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
    (fun z=>by simp [A₀]) (fun z=>by simp [B₀,et]) ir iB (by simp)
  have ac:P≪R:=(withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    dF.continuous.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (pF x)).ne')))
  have hsplit:=condExp_sub (m:=MeasurableSpace.comap T inferInstance) ia iA
  filter_upwards [p,ac.ae_le r,hsplit] with z hz hr hh
  change P[a|MeasurableSpace.comap T inferInstance] z=b (T z) at hz
  change R[A₀|MeasurableSpace.comap T inferInstance] z=B₀ (T z) at hr
  change P[a-A₀|MeasurableSpace.comap T inferInstance] z=P[a|MeasurableSpace.comap T inferInstance] z-P[A₀|MeasurableSpace.comap T inferInstance] z at hh
  rw [hh,hz,hr]
  ring

/-- Conditional expectations of the old force really are the two fibre
means in the conditional transportation bound. In the reference application
K(x,o) is the Gibbs law for J(x−cn)+‖n‖²/2. -/
theorem force {V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V][CompleteSpace V]
    (μ:Measure A)[IsProbabilityMeasure μ](K:Kernel B E)[IsMarkovKernel K]
    (c:ℝ)(F:E→V)(mF:StronglyMeasurable F)
    (iF:Integrable (fun z:A=>F z.1) μ):
    let T:=retain (O:=O) c
    let N:=fun z:A=>z.2.1
    μ.map (fun z=>(T z,N z))=μ.map T ⊗ₘ K →
    μ[(fun z:A=>F z.1)|MeasurableSpace.comap T inferInstance]=ᵐ[μ]
      fun z=>∫w,F ((T z).1-c • w) ∂K (T z):=by
  intro T N law
  let :CompleteSpace E:=FiniteDimensional.complete ℝ E
  have mN:Measurable N:=measurable_fst.comp measurable_snd
  have kk:=condDistrib_ae_eq_of_measure_eq_compProd_of_measurable T.continuous.measurable mN law
  let w:=fun x:B×E=>F (x.1.1-c • x.2)
  have mw:StronglyMeasurable w:=mF.comp_measurable (by fun_prop)
  have fEq:(fun z:A=>w (T z,N z))=fun z=>F z.1:=by
    funext z
    change F ((z.1+c • z.2.1)-c • z.2.1)=F z.1
    rw [add_sub_cancel_right]
  have post:=condExp_prod_ae_eq_integral_condDistrib T.continuous.measurable mN.aemeasurable mw (fEq.symm ▸ iF)
  rw [fEq] at post
  refine post.trans ((ae_of_ae_map T.continuous.measurable.aemeasurable kk).mono (fun z hz=>?_))
  change (∫n,w (T z,n) ∂condDistrib N T μ (T z))=_
  rw [hz]

/-- Both posterior force averages on the same actual (x,O) tape.
The original product reference is explicitly exp(-J(Y)) times its
normal factors, so its tested physical force is -DJ(Y)q. -/
theorem posterior (m:Measure A)[m.IsAddHaarMeasure](n:Measure B)[n.IsAddHaarMeasure]
    (f F:A→ℝ)(g G:B→ℝ)(df:Differentiable ℝ f)(pf:∀x,0<f x)
    (dF:Differentiable ℝ F)(pF:∀x,0<F x)(dg:ContDiff ℝ 1 g)(pg:∀x,0<g x)
    (dG:ContDiff ℝ 1 G)(pG:∀x,0<G x)
    [IsProbabilityMeasure (densityLaw m f)][IsProbabilityMeasure (densityLaw m F)]
    (c:ℝ)(q:E)(J:E→ℝ)(jC:ContDiff ℝ 1 J)(H:E×O→ℝ)(pH:∀z,0<H z)
    (product:∀x z,F (x,z)=H z*Real.exp (-J x))
    (K L:Kernel B E)[IsMarkovKernel K][IsMarkovKernel L]:
    let P:=densityLaw m f
    let R:=densityLaw m F
    let N:=densityLaw n g
    let S:=densityLaw n G
    let T:=retain (O:=O) c
    let d:=((q,0,0):A)
    let e:=((q,0):B)
    let a:=fun z:A=>fderiv ℝ (Real.log ∘ f) z d
    let b:=fun x:B=>fderiv ℝ (Real.log ∘ g) x e
    let b₀:=fun x:B=>fderiv ℝ (Real.log ∘ G) x e
    let W:=fun x:E=> -fderiv ℝ J x q
    let w:=fun z:A=>W z.1
    let avg:=fun (M:Kernel B E) (x:B)=>∫u,W (x.1-c • u) ∂M x
    P.map T=N → R.map T=S →
    P.map (fun z=>(T z,z.2.1))=P.map T ⊗ₘ K →
    R.map (fun z=>(T z,z.2.1))=R.map T ⊗ₘ L →
    Integrable a P → Integrable w P → Integrable b N → Integrable w R → Integrable b₀ S →
    (fun z=>b (T z)-b₀ (T z))=ᵐ[P] fun z=>
      P[a-w|MeasurableSpace.comap T inferInstance] z+avg K (T z)-avg L (T z):=by
  intro P R N S T d e a b b₀ W w avg lP lR kP kR ia iw ib ir ib₀
  have id_ref:(fun z:A=>fderiv ℝ (Real.log ∘ F) z d)=w:=
    funext (fun z=>reference F dF pF J (jC.differentiable (by norm_num)) H pH product z.1 q z.2)
  have t:=both m n f F g G df pf dF pF dg pg dG pG c q
  dsimp only at t
  rw [id_ref] at t
  have t':=t lP lR ia iw ib ir ib₀
  have mW:StronglyMeasurable W:=((jC.continuous_fderiv (by norm_num)).clm_apply continuous_const).neg.stronglyMeasurable
  have lp:=force P K c W mW iw kP
  have lr:=force R L c W mW ir kR
  have ac:P≪R:=(withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous'
    dF.continuous.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ (fun x=>(ENNReal.ofReal_pos.mpr (pF x)).ne')))
  filter_upwards [t',lp,ac.ae_le lr] with z hz hp hr
  exact hz.trans (congrArg₂ (·-·) (congrArg (fun v=>P[a-w|MeasurableSpace.comap T inferInstance] z+v) hp) hr)

end
end ColdStartV13.V0903ClockShearScoreRegression
#assert_standard_axioms ColdStartV13.V0903ClockShearScoreRegression.actual
#assert_standard_axioms ColdStartV13.V0903ClockShearScoreRegression.both
#assert_standard_axioms ColdStartV13.V0903ClockShearScoreRegression.force

#assert_standard_axioms ColdStartV13.V0903ClockShearScoreRegression.posterior
