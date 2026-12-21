import ColdStartV13.VisitTerminalObservedRetainedSigned
namespace ColdStartV13.VisitTerminalNormalizedMarkQuotient
open Set Real Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff
noncomputable section
set_option maxHeartbeats 500000
variable {X E:Type*}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup E][NormedSpace ℝ E]

/-- Uniform retained mark growth from true signed-numerator derivative ratios
and the true positive marginal. The marginal cancels exactly at each point;
a reciprocal Gaussian lower estimate would not provide this conclusion. -/
theorem first (f:X→E)(m:X→ℝ)(hf:ContDiff ℝ ∞ f)(hm:ContDiff ℝ ∞ m)(hp:∀x,0<m x)
    {a b c:ℝ}(hb:0≤b)(hc:0≤c)(n:ℕ)
    (hF:∀x,‖f x‖≤a*(1+‖x‖)^n*m x)
    (hD:∀x,‖fderiv ℝ f x‖≤b*(1+‖x‖)^n*m x)
    (hM:∀x,‖fderiv ℝ m x‖≤c*(1+‖x‖)^n*m x):
    let H:=fun x=>(m x)⁻¹ • f x
    ContDiff ℝ ∞ H ∧
      ∀x,‖H x‖≤a*(1+‖x‖)^n ∧ ‖fderiv ℝ H x‖≤(b+c*a)*(1+‖x‖)^(2*n):=by
  intro H
  refine ⟨(hm.inv fun x=>(hp x).ne').smul hf,?_⟩
  intro x
  let r:=1+‖x‖
  let t:=m x
  have ht:0<t:=hp x
  have hr:1≤r:=by dsimp [r];linarith [norm_nonneg x]
  have h₁:‖H x‖≤a*r^n:=by
    change ‖t⁻¹ • f x‖≤_
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left (hF x) (inv_nonneg.mpr ht.le)).trans_eq (by
      change t⁻¹*(a*r^n*t)=a*r^n
      field_simp [ht.ne'])
  refine ⟨h₁,?_⟩
  have hf1:ContDiff ℝ 1 f:=hf.of_le (by simp)
  have hm1:ContDiff ℝ 1 m:=hm.of_le (by simp)
  have h:=(((hasDerivAt_inv ht.ne').comp_hasFDerivAt x (hm1.differentiable_one x).hasFDerivAt).smul
    (hf1.differentiable_one x).hasFDerivAt).fderiv
  change fderiv ℝ H x=t⁻¹ • fderiv ℝ f x+((-(t^2)⁻¹) • fderiv ℝ m x).smulRight (f x) at h
  rw [h]
  have hdf:‖t⁻¹ • fderiv ℝ f x‖≤b*r^n:=by
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    exact (mul_le_mul_of_nonneg_left (hD x) (inv_nonneg.mpr ht.le)).trans_eq (by
      change t⁻¹*(b*r^n*t)=b*r^n
      field_simp [ht.ne'])
  have hdM:‖((-(t^2)⁻¹) • fderiv ℝ m x).smulRight (f x)‖≤c*a*r^(2*n):=by
    rw [ContinuousLinearMap.norm_smulRight_apply,norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
    calc
      _ ≤ ((t^2)⁻¹ * (c*r^n*t))*(a*r^n*t) := mul_le_mul
        (mul_le_mul_of_nonneg_left (hM x) (by positivity)) (hF x) (norm_nonneg _) (by positivity)
      _ = _:=by rw [show 2*n=n+n by omega,pow_add];field_simp [ht.ne']
  change _≤(b+c*a)*r^(2*n)
  refine (norm_add_le _ _).trans ((add_le_add hdf hdM).trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (show n≤2*n by omega)) hb) le_rfl
end
end ColdStartV13.VisitTerminalNormalizedMarkQuotient
#print axioms ColdStartV13.VisitTerminalNormalizedMarkQuotient.first
namespace ColdStartV13.VisitTerminalSameObservedMark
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
    (F:H×V→E)(hF:ContDiff ℝ ∞ F)(iF:Integrable F ρ)(hA:Relative (fun x=>p x • F x) p)
    (C:H×V→L[ℝ]G){σ:ℝ}(hσ:0<σ):
    let old:=ρ.prod (stdGaussian G)
    let O:=fun x:((H×V)×G)=>(x.1.1,C x.1+σ • x.2)
    ∃φ:H×G→E, ContDiff ℝ ∞ φ ∧
      (∃B≥0,∃n:ℕ,∀y,‖φ y‖≤B*(1+‖y‖)^n ∧ ‖fderiv ℝ φ y‖≤B*(1+‖y‖)^n) ∧
      old[(fun x=>F x.1)|MeasurableSpace.comap O inferInstance]=ᵐ[old] (fun x=>φ (O x)):=by
  intro old O
  let J:=shear C σ hσ.ne'
  obtain ⟨c,hc,hJ,hO,hRet,hT,hω,hM,hM0,hLogs⟩:=VisitTerminalObservedImpulseEnvelope.actual
    ρ m₀ m₁ p hρ hp hp0 ht e hR C hσ
  let q:=fun y:((H×G)×V)=>pairDensity p (J.symm y)*c
  let G₀:=fun y:((H×G)×V)=>F (J.symm y).1
  let mass:=fun y:H×G=>∫k:V,q (y,k)
  let num:=fun y:H×G=>∫k:V,q (y,k) • G₀ (y,k)
  let b:=fun y=>(mass y)⁻¹ • num y
  obtain ⟨hN,hNr⟩:=VisitTerminalObservedSignedPayload.actual p hp hp0 F hF hA C σ hσ c hc
  obtain ⟨hNc,hNr'⟩:=signed q (hω.of_le (by simp)) hT _ hN hNr
  obtain ⟨d₀,hd₀,m₀',h₀⟩:=hNr' 0
  obtain ⟨d₁,hd₁,m₁',h₁⟩:=hNr' 1
  obtain ⟨d₂,hd₂,m₂',h₂⟩:=hLogs 0
  have hM1:ContDiff ℝ 1 mass:=hM.of_le (by simp)
  have hmD(y:H×G):‖fderiv ℝ mass y‖≤d₂*(1+‖y‖)^m₂'*mass y:=by
    have hlog:=((hM1.differentiable_one y).hasFDerivAt.log (hM0 y).ne').fderiv
    have h:=h₂ y
    change ‖iteratedFDeriv ℝ 1 (log ∘ mass) y‖≤_ at h
    rw [norm_iteratedFDeriv_one,show fderiv ℝ (log ∘ mass) y=fderiv ℝ (fun s=>log (mass s)) y from rfl,
      hlog,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hM0 y).le)] at h
    change (mass y)⁻¹*‖fderiv ℝ mass y‖≤_ at h
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h (hM0 y).le)
    rw [mul_comm (mass y)⁻¹ ‖fderiv ℝ mass y‖,mul_assoc,inv_mul_cancel₀ (hM0 y).ne',mul_one]
  let k:=m₀'+m₁'+m₂'
  have a(y:H×G):1≤1+‖y‖:=by linarith [norm_nonneg y]
  have e₀(y:H×G):‖num y‖≤d₀*(1+‖y‖)^k*mass y:=by
    have h:=h₀ y
    rw [norm_iteratedFDeriv_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a y) (by dsimp [k];omega)) hd₀) (hM0 y).le)
  have e₁(y:H×G):‖fderiv ℝ num y‖≤d₁*(1+‖y‖)^k*mass y:=by
    have h:=h₁ y
    rw [norm_iteratedFDeriv_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a y) (by dsimp [k];omega)) hd₁) (hM0 y).le)
  have e₂(y:H×G):‖fderiv ℝ mass y‖≤d₂*(1+‖y‖)^k*mass y:=
    (hmD y).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a y) (by dsimp [k];omega)) hd₂) (hM0 y).le)
  obtain ⟨hb,hbB⟩:=VisitTerminalNormalizedMarkQuotient.first num mass hNc hM hM0 hd₁ hd₂ k e₀ e₁ e₂
  refine ⟨b,hb,⟨d₀+d₁+d₂*d₀,by positivity,2*k,?_⟩,?_⟩
  · intro y
    obtain ⟨h,j⟩:=hbB y
    exact ⟨h.trans (mul_le_mul (by linarith [mul_nonneg hd₂ hd₀])
      (pow_le_pow_right₀ (a y) (by omega)) (by positivity) (by positivity)),
      j.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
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
  rw [hx,hy]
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
end ColdStartV13.VisitTerminalSameObservedMark
#print axioms ColdStartV13.VisitTerminalSameObservedMark.conditional
