import ColdStartV13.VisitTerminalPhysicalScalarContinuity
namespace ColdStartV13.VisitTerminalUpperScoreRegression
open Set MeasureTheory
open ColdStartV13.VisitTerminalBoundedIBP ColdStartV13.VisitTerminalTestedScore
open ColdStartV13.VisitTerminalWeakUniqueness ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 850000
variable {A S:Type*}[NormedAddCommGroup A][NormedSpace ℝ A][MeasurableSpace A][BorelSpace A][FiniteDimensional ℝ A]
  [NormedAddCommGroup S][NormedSpace ℝ S][mS:MeasurableSpace S][BorelSpace S][FiniteDimensional ℝ S]
/-- True old-to-observed score under a linear channel. The source-side test
direction is the coisometric lift of the observed direction in the spare row
application. No score projection or conditional identity is a premise. -/
theorem true_score (m:Measure A)[m.IsAddHaarMeasure](n:Measure S)[n.IsAddHaarMeasure]
    (P:A→ℝ)(Q:S→ℝ)(hP:Differentiable ℝ P)(pP:∀z,0<P z)(hQ:Differentiable ℝ Q)(pQ:∀z,0<Q z)
    [IsProbabilityMeasure (densityLaw m P)] (T:A→L[ℝ]S)(hL:(densityLaw m P).map T=densityLaw n Q)
    (v:A)(base:S→ℝ)(mB:Measurable base)(M:A→ℝ)(W:S→ℝ)(mW:Measurable W)
    (src:∀x,M x=fderiv ℝ (Real.log ∘ P) x v+base (T x))
    (dst:∀y,W y=fderiv ℝ (Real.log ∘ Q) y (T v)+base y)
    (iM:Integrable M (densityLaw m P))(iW:Integrable W (densityLaw n Q))(iB:Integrable base (densityLaw n Q)):
    (densityLaw m P)[M|mS.comap T]=ᵐ[densityLaw m P] (W ∘ T):=by
  let μ:=densityLaw m P
  let ν:=densityLaw n Q
  let I:=ContinuousLinearMap.id ℝ S
  have hT:Measurable T:=T.continuous.measurable
  have mt:MeasurePreserving T μ ν:=⟨hT,hL⟩
  let :IsProbabilityMeasure ν:=mt.map_eq ▸ ((Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 (inferInstance:IsProbabilityMeasure μ))
  have iW':Integrable (W ∘ T) μ:=mt.integrable_comp_of_integrable iW
  have iB':Integrable (base ∘ T) μ:=mt.integrable_comp_of_integrable iB
  have h:=VisitTerminalWeakUniqueness.strong μ T hT M (W ∘ T) iM iW' (by
    intro φ hφ hc
    have h₁:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
    obtain ⟨a,ha⟩:=hc.exists_bound_of_continuous hφ.continuous
    obtain ⟨b,hb⟩:=(hc.fderiv ℝ).exists_bound_of_continuous (h₁.continuous_fderiv (by norm_num))
    have hK(y:S):‖φ y‖≤max a b ∧ ‖fderiv ℝ φ y‖≤max a b:=⟨(ha y).trans (le_max_left ..),(hb y).trans (le_max_right ..)⟩
    have sold:=tested m P pP hP T v φ h₁ _ hK (base ∘ T) M iM iB' src
    have snew:=tested n Q pQ hQ I (T v) φ h₁ _ hK base W iW iB dst
    have toOld:=tested_cond μ T hT φ hφ.continuous.measurable M iM
      (iM.bdd_mul (hφ.continuous.measurable.comp hT).aestronglyMeasurable (ae_of_all _ (fun x=>ha (T x))))
    have toNew:=tested_cond ν I I.continuous.measurable φ hφ.continuous.measurable W iW
      (iW.bdd_mul hφ.continuous.aestronglyMeasurable (ae_of_all _ ha))
    change (∫x,fderiv ℝ φ (T x) (T v) ∂μ)=(∫x,φ (T x)*base (T x) ∂μ)-_ at sold
    change (∫y,fderiv ℝ φ y (T v) ∂ν)=(∫y,φ y*base y ∂ν)-_ at snew
    rw [toOld] at sold;rw [toNew] at snew
    have lift (H:S→ℝ)(mH:Measurable H):(∫x,H (T x) ∂μ)=∫y,H y ∂ν:=by
      rw [←mt.map_eq];exact (integral_map hT.aemeasurable mH.aestronglyMeasurable).symm
    have hD:=lift (fun y=>fderiv ℝ φ y (T v)) (((ContinuousLinearMap.apply ℝ ℝ (T v)).continuous.comp (h₁.continuous_fderiv (by norm_num))).measurable)
    have hB:=lift (fun y=>φ y*base y) (hφ.continuous.measurable.mul mB)
    have hW:=lift (fun y=>φ y*W y) (hφ.continuous.measurable.mul mW)
    rw [hD,hB] at sold
    change (∫x,φ (T x)*M x ∂μ)=∫x,φ (T x)*W (T x) ∂μ
    rw [hW];simpa only [I,ContinuousLinearMap.id_apply,sub_right_inj] using sold.symm.trans snew)
  exact h.trans ((condExp_of_stronglyMeasurable hT.comap_le
    (mW.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)) iW').eventuallyEq)
end
end ColdStartV13.VisitTerminalUpperScoreRegression
#print axioms ColdStartV13.VisitTerminalUpperScoreRegression.true_score
namespace ColdStartV13.VisitTerminalNativeUpperScores
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitTerminalUpperScoreRegression ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitTerminalGaussianScore (log_normal)
open ColdStartV13.RelativeDeBruijn
noncomputable section
variable {S E:Type*}[NormedAddCommGroup S][NormedSpace ℝ S][FiniteDimensional ℝ S][MeasurableSpace S][BorelSpace S]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
set_option maxHeartbeats 820000
local notation "X" => S×E
local notation "A" => (S×E)×E
def den (P:X→ℝ)(a:A):=P a.1*stdDensity a.2
def read (σ τ:ℝ):A→L[ℝ]X:=
  let x:=ContinuousLinearMap.fst ℝ X E
  let s:=ContinuousLinearMap.snd ℝ S E
  let y:=ContinuousLinearMap.fst ℝ S E
  (y.comp x).prod (σ • s.comp x+τ • ContinuousLinearMap.snd ℝ X E)
def up (Q:X→ℝ)(B:S→ℝ)(v:S)(w:E)(x:X):=fderiv ℝ (Real.log ∘ Q) x (v,w)+B x.1+inner ℝ x.2 w
def old (P:X→ℝ)(B:S→ℝ)(v:S)(w:E)(σ:ℝ)(x:X):=fderiv ℝ (Real.log ∘ P) x (v,σ • w)+B x.1+inner ℝ x.2 (σ • w)
/-- Exact native old-to-spare score; the independent noise cancels before the
conditioning. Retained directions (including the original Y score), the
normalized pure spare z, and the transverse e^T E all use this same law. -/
theorem projected (m:Measure X)[m.IsAddHaarMeasure](P Q:X→ℝ)(hP:ContDiff ℝ 2 P)(pP:∀x,0<P x)
    (hQ:ContDiff ℝ 2 Q)(pQ:∀x,0<Q x)[IsProbabilityMeasure (densityLaw m P)]
    (σ τ:ℝ)(hστ:σ^2+τ^2=1)(B:S→ℝ)(mB:Measurable B)(v:S)(w:E)
    (hLaw:((densityLaw m P).prod (stdGaussian E)).map (read σ τ)=densityLaw m Q)
    (iM:Integrable (old P B v w σ) (densityLaw m P))(iW:Integrable (up Q B v w) (densityLaw m Q))
    (iB:Integrable (fun y:X=>B y.1+inner ℝ y.2 w) (densityLaw m Q)):
    let μ:=(densityLaw m P).prod (stdGaussian E)
    μ[(fun a:A=>old P B v w σ a.1)|(inferInstance:MeasurableSpace X).comap (read σ τ)]=ᵐ[μ]
      (fun a=>up Q B v w (read σ τ a)):=by
  intro μ
  let ν:=densityLaw m Q
  let m':=m.prod (volume:Measure E)
  let P':=den P
  have hden:μ=densityLaw m' P':=by
    dsimp only [μ,m',P',den,densityLaw]
    rw [stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity hP.continuous.measurable.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    congr 1;funext z
    exact (ENNReal.ofReal_mul (pP z.1).le).symm
  let :IsProbabilityMeasure (densityLaw m' P'):=hden ▸ (inferInstanceAs (IsProbabilityMeasure μ))
  have hP':Differentiable ℝ P':=(hP.differentiable (by norm_num)).comp differentiable_fst |>.mul
    ((stdDensity_contDiff.differentiable (by norm_num)).comp differentiable_snd)
  have pP'(a:A):0<P' a:=mul_pos (pP _) (stdDensity_pos _)
  let j:A:=((v,σ • w),τ • w)
  let T:=read (S:=S) (E:=E) σ τ
  have hj:T j=(v,w):=by
    change (v,σ • (σ • w)+τ • (τ • w))=(v,w)
    rw [smul_smul,smul_smul,←add_smul,←sq,←sq,hστ,one_smul]
  let base:=fun x:X=>B x.1+inner ℝ x.2 w
  let M:=fun a:A=>old P B v w σ a.1
  let W:=up Q B v w
  have mW:Measurable W:=by
    let D:=fderiv ℝ (Real.log ∘ Q)
    have mD:Measurable D:=((hQ.log (fun z=>(pQ z).ne')).continuous_fderiv (by norm_num)).measurable
    exact ((((ContinuousLinearMap.apply ℝ ℝ (v,w)).continuous.measurable.comp mD).add (mB.comp measurable_fst)).add
      (continuous_snd.inner continuous_const).measurable)
  have hsrc(z:A):M z=fderiv ℝ (Real.log ∘ P') z j+base (T z):=by
    let fs:=ContinuousLinearMap.fst ℝ X E
    let sn:=ContinuousLinearMap.snd ℝ X E
    let L:=fun z:A=>Real.log (P z.1)
    let G:=fun z:A=>Real.log (stdDensity z.2)
    have hjoint:Real.log ∘ P'=L+G:=funext (fun x=>Real.log_mul (pP x.1).ne' (stdDensity_pos x.2).ne')
    have l:HasFDerivAt L ((fderiv ℝ (Real.log ∘ P) z.1).comp fs) z:=
      (((hP.log (fun x=>(pP x).ne')).differentiable (by norm_num) z.1).hasFDerivAt).comp z fs.hasFDerivAt
    have g:HasFDerivAt G ((fderiv ℝ (Real.log ∘ stdDensity) z.2).comp sn) z:=
      (((stdDensity_contDiff.log (fun x=>(stdDensity_pos x).ne')).differentiable (by norm_num) z.2).hasFDerivAt).comp z sn.hasFDerivAt
    rw [hjoint,(l.add g).fderiv]
    change _=fderiv ℝ (Real.log ∘ P) z.1 (v,σ • w)+fderiv ℝ (fun x:E=>Real.log (stdDensity x)) z.2 (τ • w)+
      (B z.1.1+inner ℝ (σ • z.1.2+τ • z.2) w)
    simp only [log_normal,inner_add_left,real_inner_smul_left,real_inner_smul_right,M,old];ring
  have hdst(x:X):W x=fderiv ℝ (Real.log ∘ Q) x (T j)+base x:=by rw [hj];dsimp only [W,up,base];ring
  have hM:Integrable M (densityLaw m' P'):=hden ▸ (iM.comp_fst (ν:=stdGaussian E))
  have h:=true_score m' m P' Q hP' pP' (hQ.differentiable (by norm_num)) pQ T (hden ▸ hLaw)
    j base ((mB.comp measurable_fst).add (continuous_snd.inner continuous_const).measurable) M W mW hsrc hdst hM iW iB
  rw [←hden] at h
  exact h
end
end ColdStartV13.VisitTerminalNativeUpperScores
#print axioms ColdStartV13.VisitTerminalNativeUpperScores.projected

