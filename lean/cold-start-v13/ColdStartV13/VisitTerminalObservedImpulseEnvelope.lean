import ColdStartV13.VisitTerminalNativeImpulseEnvelope
namespace ColdStartV13.VisitTerminalObservedImpulseEnvelope
open Set Real MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitTerminalFiniteMarginalJets ColdStartV13.VisitTerminalNativeImpulseEnvelope
open ColdStartV13.VisitTerminalFiberDensity ColdStartV13.VisitFiniteGaussianProjection
open ColdStartV13.VisitStackPolynomialLogTransport ColdStartV13.VisitStackPrechartLogProduct
open ColdStartV13.VisitStackBoundedJetLinear ColdStartV13.VisitStackExponentialDensityJet
open private pair_bounds from ColdStartV13.VisitAmbientGaussianBounds
open scoped ContDiff ENNReal
noncomputable section
set_option maxHeartbeats 1000000

variable {H V E:Type*}[NormedAddCommGroup H][NormedSpace ℝ H]
 [NormedAddCommGroup V][InnerProductSpace ℝ V]
 [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]

/-- Keep H=(Y,N), replace the fresh G by the actual noisy row o, keep all old
nuisance coordinates V. Increment in h does not change H or the old bank. -/
def shear [FiniteDimensional ℝ H][FiniteDimensional ℝ V] (C:H×V→L[ℝ]E)(σ:ℝ)(hσ:σ≠0):((H×V)×E)≃L[ℝ]((H×E)×V):=
  ({toFun:=fun x=>((x.1.1,C x.1+σ • x.2),x.1.2)
    invFun:=fun y=>((y.1.1,y.2),σ⁻¹ • (y.1.2-C (y.1.1,y.2)))
    left_inv:=fun z=>by
      refine Prod.ext rfl ?_
      change σ⁻¹ • (C z.1+σ • z.2-C z.1)=z.2
      rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hσ,one_smul]
    right_inv:=fun z=>by
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change C (z.1.1,z.2)+σ • (σ⁻¹ • (z.1.2-C (z.1.1,z.2)))=z.1.2
      rw [smul_smul,mul_inv_cancel₀ hσ,one_smul];abel
    map_add':=fun a b=>by
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change C (a.1+b.1)+σ • (a.2+b.2)=(C a.1+σ • a.2)+(C b.1+σ • b.2)
      rw [map_add,smul_add];abel
    map_smul':=fun r x=>by
      refine Prod.ext (Prod.ext rfl ?_) rfl
      change C (r • x.1)+σ • (r • x.2)=r • (C x.1+σ • x.2)
      rw [map_smul,smul_add,smul_comm σ r] } : ((H×V)×E)≃ₗ[ℝ]((H×E)×V)).toContinuousLinearEquiv

theorem gaussian [MeasurableSpace E][BorelSpace E] (p:H×V→ℝ)(ht:TameRatio p 1):TameRatio (pairDensity (E:=E) p) 1:=by
  obtain ⟨hC,C,L,c,b,D,hC₀,hL,hc,hb,hD,hup,hlo,hd⟩:=ht
  have hp(z:H×V):0≤p z:=(by positivity:0≤L*exp (-b*‖z‖^2)).trans (hlo z)
  obtain ⟨Q,a,P,v,hQ,ha,hP,hv,htop,hmin⟩:=pair_bounds (E:=E) hC₀ hc hL hb hup hlo
  refine ⟨(hC.comp contDiff_fst).mul ((show ContDiff ℝ 1 (stdDensity (E:=E)) from stdDensity_contDiff.of_le (by norm_num)).comp contDiff_snd),Q,P,a,v,D+1,hQ,hP,ha,hv,by linarith,htop,hmin,?_⟩
  intro z
  simpa only [pow_one] using normed_pair_gradient (E:=E) p hC.differentiable_one hp hD (by simpa only [pow_one] using hd) z

variable [FiniteDimensional ℝ H][FiniteDimensional ℝ V]
  [MeasurableSpace H][BorelSpace H][MeasurableSpace V][BorelSpace V][MeasurableSpace E][BorelSpace E]
/-- Exact observed position+side and noisy row density on the original
Gaussian law, with the actual retained density computed by integrating the
same positive joint Haar density. Not an independent recomputation of the row. -/
theorem actual (ρ:Measure (H×V))(m₀:Measure (H×V))[m₀.IsAddHaarMeasure]
    (m₁:Measure (H×E))[m₁.IsAddHaarMeasure]
    (p:H×V→ℝ)(hρ:ρ=densityLaw m₀ p)(hp:ContDiff ℝ ω p)(hpos:∀x,0<p x)(ht:TameRatio p 1)
    (e:ℕ→ℕ)(hR:∀k,∃C≥0,∀x,‖iteratedFDeriv ℝ k p x‖≤C*(1+‖x‖)^(e k)*p x)
    (C:H×V→L[ℝ]E){σ:ℝ}(hσ:0<σ):
    let J:=shear C σ hσ.ne'
    ∃c>0, let g:=fun x=>pairDensity p (J.symm x)*c
      let m:=fun y=>∫k:V,g (y,k)
      ((ρ.prod (stdGaussian E)).map J)=densityLaw (m₁.prod (volume:Measure V)) g ∧
      (∀x,(J x).1=(x.1.1,C x.1+σ • x.2)) ∧
      ((ρ.prod (stdGaussian E)).map (fun x=> (x.1.1,C x.1+σ • x.2)))=densityLaw m₁ m ∧
      TameRatio g 1 ∧ ContDiff ℝ ω g ∧
      ContDiff ℝ ∞ m ∧ (∀x,0<m x) ∧
      (∀k,∃D≥0,∃t:ℕ,∀x,‖iteratedFDeriv ℝ (k+1) (log ∘ m) x‖≤D*(1+‖x‖)^t):=by
  intro J
  let M:=m₀.prod (volume:Measure E)
  let : M.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure m₀ (volume:Measure E)
  let : (m₁.prod (volume:Measure V)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure m₁ (volume:Measure V)
  have hSrc:ρ.prod (stdGaussian E)=densityLaw M (pairDensity p):=by
    rw [hρ,stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity hp.continuous.measurable.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ (fun x=>(ENNReal.ofReal_mul (hpos x.1).le).symm))
  obtain ⟨c,hc,hM,hG⟩:=VisitTerminalFiberDensity.linear M (m₁.prod (volume:Measure V)) J (pairDensity p) (gaussian p ht)
  let g:=fun x:((H×E)×V)=>pairDensity p (J.symm x)*c
  let T:((H×E)×V)→L[ℝ](H×V):=(ContinuousLinearMap.fst ℝ _ _).comp J.symm.toContinuousLinearMap
  let P:((H×E)×V)→L[ℝ]E:=(ContinuousLinearMap.snd ℝ _ _).comp J.symm.toContinuousLinearMap
  let a:=(log ∘ p) ∘ T
  let b:=gaussLog ∘ P
  let f:=((fun _:((H×E)×V)=>log c)+a)+b
  have ha:ContDiff ℝ ω a:=(hp.log fun x=>(hpos x).ne').comp T.contDiff
  have hb:ContDiff ℝ ω b:=gaussLogAnalytic.comp P.contDiff
  have hf:ContDiff ℝ ω f:=(contDiff_const.add ha).add hb
  have he:g=(fun x=>exp (f x)):=by
    funext x
    change p (T x)*stdDensity (P x)*c=exp ((log c+log (p (T x)))+gaussLog (P x))
    rw [exp_add,exp_add,exp_log hc,exp_log (hpos _),←stdDensity_exp_log];ring
  have hω:ContDiff ℝ ω g:=he.symm ▸ hf.exp
  have R(k:ℕ):∃D≥0,∃t:ℕ,∀x,‖iteratedFDeriv ℝ k g x‖≤D*(1+‖x‖)^t*g x:=by
    obtain ⟨r,hR'⟩:=log_poly hp hpos e hR k
    have hA:=poly_comp (log ∘ p) T (hp.log fun x=>(hpos x).ne') T.contDiff hR' (linear T k) T.lipschitzWith
    have hB:=poly_comp gaussLog P gaussLogAnalytic P.contDiff (gaussLog_jet k) (linear P k) P.lipschitzWith
    have hC:PolyJets (fun _:((H×E)×V)=>log c) k 0:=by
      refine ⟨1,le_rfl,?_⟩
      intro j hj _ x
      rw [iteratedFDeriv_const_of_ne (by omega: j≠0),Pi.zero_apply,norm_zero]
      positivity
    obtain ⟨D,hD,hD'⟩:=add_poly _ b (contDiff_const.add ha) hb (add_poly _ a contDiff_const ha hC hA) hB
    refine ⟨(k.factorial:ℝ)*D^k,by positivity,((0+r)+1)*k,?_⟩
    intro x;rw [he];exact exp_ratio f hf hD hD' x
  choose D hD z hRat using R
  have hG' := hG
  obtain ⟨_,A,L,α,β,_,hA,hL,hα,hβ,_,hUp,hLo,_⟩:=hG'
  obtain ⟨hm,hm0,hmR⟩:=marginal g (hω.of_le (by simp)) hA hL hα hβ hUp hLo z
    (fun k=>⟨D k,hD k,hRat k⟩)
  let m:=fun y=>∫k:V,g (y,k)
  have hRet:(densityLaw (m₁.prod (volume:Measure V)) g).map Prod.fst=densityLaw m₁ m:=by
    have co:Measurable (ENNReal.ofReal ∘ g):=hω.continuous.measurable.ennreal_ofReal
    ext S hS
    unfold densityLaw
    rw [Measure.map_apply measurable_fst hS,withDensity_apply _ (measurable_fst hS),withDensity_apply _ hS]
    change (∫⁻ x in Prod.fst ⁻¹' S,ENNReal.ofReal (g x) ∂m₁.prod (volume:Measure V))=_
    rw [show Prod.fst ⁻¹' S=S ×ˢ univ by ext x;simp]
    have hTon:=setLIntegral_prod (μ:=m₁) (ν:=(volume:Measure V)) (s:=S) (t:=univ)
      (fun x=>ENNReal.ofReal (g x)) (show AEMeasurable (fun x=>ENNReal.ofReal (g x)) _ from co.aemeasurable)
    rw [hTon]
    apply lintegral_congr
    intro y
    rw [Measure.restrict_univ]
    have hInt:Integrable (fun k:V=>g (y,k)) volume:=by
      refine ((PosteriorEntropyEnvelope.gaussian_volume_integrable (E:=V) hα).const_mul A).mono'
        ((hω.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) (ae_of_all _ (fun k=>?_))
      have hP:0≤g (y,k):=(by positivity:0≤L*exp (-β*‖(y,k)‖^2)).trans (hLo _)
      rw [Real.norm_of_nonneg hP]
      exact (hUp (y,k)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg k) (norm_snd_le (y,k)) 2) (by linarith))) hA.le)
    exact (ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun k=>by
      exact (show 0≤L*exp (-β*‖(y,k)‖^2) by positivity).trans (hLo _)))).symm
  refine ⟨c,hc,hSrc ▸ hM,fun _=>rfl,?_,hG,hω,hm,hm0,?_⟩
  · change (ρ.prod (stdGaussian E)).map (Prod.fst ∘ J)=_
    rw [←Measure.map_map measurable_fst J.continuous.measurable,hSrc,hM];exact hRet
  · exact log_ratio hm hm0 z hmR
end
end ColdStartV13.VisitTerminalObservedImpulseEnvelope
#print axioms ColdStartV13.VisitTerminalObservedImpulseEnvelope.actual
