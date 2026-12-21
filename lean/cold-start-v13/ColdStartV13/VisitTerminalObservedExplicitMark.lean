import ColdStartV13.VisitTerminalSameLawMarkQuotient
namespace ColdStartV13.VisitTerminalObservedExplicitMark
open Set Real MeasureTheory ProbabilityTheory Filter
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitTerminalObservedImpulseEnvelope ColdStartV13.VisitTerminalObservedSignedPayload
open ColdStartV13.VisitTerminalRetainedSignedProjection ColdStartV13.VisitTerminalFiniteMarginalJets
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitTerminalSignedNativeNumerator
open scoped ContDiff ProbabilityTheory MeasureTheory ENNReal
noncomputable section
set_option maxHeartbeats 900000
variable {H V G E:Type*}[NormedAddCommGroup H][NormedSpace ℝ H][FiniteDimensional ℝ H]
 [NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
 [NormedAddCommGroup G][InnerProductSpace ℝ G][FiniteDimensional ℝ G]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][CompleteSpace E]
 [MeasurableSpace H][BorelSpace H][MeasurableSpace V][BorelSpace V][MeasurableSpace G][BorelSpace G]


/-- Literal Bayes version of the terminal mark. The normalizer is its own
true observed Haar marginal, not any modeled Gaussian input. -/
theorem conditional
    (ρ:Measure (H×V))[IsProbabilityMeasure ρ](m₀:Measure (H×V))[m₀.IsAddHaarMeasure]
    (m₁:Measure (H×G))[m₁.IsAddHaarMeasure]
    (p:H×V→ℝ)(hρ:ρ=densityLaw m₀ p)(hp:ContDiff ℝ ω p)(hp0:∀x,0<p x)(ht:TameRatio p 1)
    (e:ℕ→ℕ)(hR:∀k,∃C≥0,∀x,‖iteratedFDeriv ℝ k p x‖≤C*(1+‖x‖)^(e k)*p x)
    (F:H×V→E)(hF:ContDiff ℝ ∞ F)(iF:Integrable F ρ)
    (C:H×V→L[ℝ]G){σ:ℝ}(hσ:0<σ):
    let old:=ρ.prod (stdGaussian G)
    let O:=fun x:((H×V)×G)=>(x.1.1,C x.1+σ • x.2)
    let J:=shear C σ hσ.ne'
    let r:=fun z:((H×G)×V)=>pairDensity p (J.symm z)
    let N:=fun y:H×G=>∫k:V,r (y,k) • F (J.symm (y,k)).1
    let M:=fun y:H×G=>∫k:V,r (y,k)
    let b:=fun y=>(M y)⁻¹ • N y
    old[(fun x=>F x.1)|MeasurableSpace.comap O inferInstance]=ᵐ[old] (fun x=>b (O x)):=by
  intro old O J r N M b
  obtain ⟨c,hc,hJ,hO,_,hT,hω,_,hM0,_⟩:=VisitTerminalObservedImpulseEnvelope.actual
    ρ m₀ m₁ p hρ hp hp0 ht e hR C hσ
  let q:=fun y:((H×G)×V)=>pairDensity p (J.symm y)*c
  let G₀:=fun y:((H×G)×V)=>F (J.symm y).1
  let mass:=fun y:H×G=>∫k:V,q (y,k)
  let num:=fun y:H×G=>∫k:V,q (y,k) • G₀ (y,k)
  have eM(y:H×G):mass y=c*M y:=by
    change (∫k:V,r (y,k)*c)=c*(∫k:V,r (y,k))
    rw [integral_mul_const,mul_comm]
  have eN(y:H×G):num y=c • N y:=by
    change (∫k:V,(r (y,k)*c) • G₀ (y,k))=c • (∫k:V,r (y,k) • G₀ (y,k))
    simp_rw [mul_comm _ c,←smul_smul,integral_smul]
  have hb(y:H×G):(mass y)⁻¹ • num y=b y:=by
    have hProd:0<c*M y:=by rw [←eM];exact hM0 y
    have hMy:0<M y:=pos_of_mul_pos_right hProd hc.le
    rw [eM,eN,smul_smul,show (c*M y)⁻¹*c=(M y)⁻¹ by field_simp [hc.ne',hMy.ne']]
  let obs:=old.map J
  let :IsProbabilityMeasure obs:=(Measure.isProbabilityMeasure_map_iff J.continuous.measurable.aemeasurable).2 inferInstance
  have hh:obs=densityLaw (m₁.prod (volume:Measure V)) q:=hJ
  have hk:=VisitTerminalFixedSideKernel.actual m₁ q hT obs hh
  let R:=fun x:((H×V)×G)=>(J x).2
  have mR:Measurable R:=measurable_snd.comp J.continuous.measurable
  have mG:StronglyMeasurable G₀:=(hF.continuous.comp (continuous_fst.comp J.symm.continuous)).stronglyMeasurable
  have mO:Measurable O:=by
    rw [show O=Prod.fst ∘ J from rfl]
    exact measurable_fst.comp J.continuous.measurable
  have eval(x:((H×V)×G)):G₀ (O x,R x)=F x.1 := by
    change F ((J.symm (J x)).1)=_
    rw [J.symm_apply_apply]
  have hI:Integrable (fun x:((H×V)×G)=>G₀ (O x,R x)) old:=by simp_rw [eval];exact iF.comp_fst _
  have hCond:=condExp_prod_ae_eq_integral_condDistrib mO mR.aemeasurable mG hI
  have law:condDistrib R O old=obs.condKernel:=by
    have hEq:(old.map (fun x=>(O x,R x)))=obs:=
      congrArg (fun f=>old.map f) (funext (fun x=>Prod.ext (hO x).symm rfl))
    have aux (a b:Measure ((H×G)×V))[IsFiniteMeasure a][IsFiniteMeasure b](h:a=b):a.condKernel=b.condKernel:=by subst b;rfl
    rw [condDistrib]
    exact aux _ _ hEq
  simp_rw [eval,law] at hCond
  have hObs:old.map O=obs.fst:=by
    change old.map (Prod.fst ∘ J)=_
    rw [←Measure.map_map measurable_fst J.continuous.measurable];rfl
  have hGood:∀ᵐy∂old.map O,obs.condKernel y=densityLaw volume (fun k=>q (y,k)/mass y):=by rw [hObs];exact hk
  have hLift:=ae_of_ae_map mO.aemeasurable hGood
  have hQ(y:((H×G)×V)):0<q y:=mul_pos (mul_pos (hp0 _) (stdDensity_pos _)) hc
  filter_upwards [hCond,hLift] with x hx hy
  rw [hx,hy,←hb]
  let y:=O x
  change (∫k:V,G₀ (y,k) ∂densityLaw volume (fun k=>q (y,k)/mass y))=(mass y)⁻¹ • num y
  unfold densityLaw
  have mD:Measurable (fun k:V=>ENNReal.ofReal (q (y,k)/mass y)):=
    ((hω.continuous.comp (continuous_const.prodMk continuous_id)).measurable.div_const _).ennreal_ofReal
  have hd := integral_withDensity_eq_integral_toReal_smul (μ:=(volume:Measure V)) mD
    (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) (fun k=>G₀ (y,k))
  change (∫k:V,G₀ (y,k) ∂volume.withDensity (fun k=>ENNReal.ofReal (q (y,k)/mass y))) = _
  rw [hd]
  have point(k:V):(ENNReal.ofReal (q (y,k)/mass y)).toReal • G₀ (y,k)=
      (mass y)⁻¹ • (q (y,k) • G₀ (y,k)):=by
    rw [ENNReal.toReal_ofReal (div_nonneg (hQ _).le (hM0 y).le),smul_smul,div_eq_mul_inv,mul_comm]
  simp_rw [point]
  exact integral_smul _ _

end
end ColdStartV13.VisitTerminalObservedExplicitMark
#print axioms ColdStartV13.VisitTerminalObservedExplicitMark.conditional
