import ColdStartV13.VisitTerminalFixedImpulseMix
import ColdStartV13.HeatSpatialJets
set_option maxHeartbeats 620000
namespace ColdStartV13.VisitTerminalGaussianImpulse
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalReadGeometry
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalKernelContinuity
noncomputable section
set_option maxHeartbeats 680000
variable {S C E:Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Pathwise equality on the exactly shared G, before any conditional expectation:
the Gaussian likelihood momentum score and Gaussian flow velocity use the same
variance as the original (not a second conditional Gaussian). -/
theorem same (x:Tape S C E) (e l:C) {χ p h:ℝ} (hp:0<p) (hv:0<1/p-χ*h^2):
    let b:=gain p
    let z: E×E := (x.2.1 e,x.2.1 (e-l))
    let t:=path l e χ p h
    let o:=line t x
    vel b χ p h z o=line (speed l e χ p h) x ∧
       sp b χ p h z o= -t.2⁻¹ • x.2.2 := by
  intro b z t o
  have hb:0<b:=VisitTerminalJointFactor.gain_pos hp
  let g:=Real.sqrt (1/p-χ*h^2)
  have hg:0<g:=Real.sqrt_pos.2 hv
  have hvar:0<var b χ p h:=mul_pos (sq_pos_of_pos hb) hv
  have he:Real.sqrt (var b χ p h)=b*g:=by rw [var,Real.sqrt_mul (sq_nonneg b),Real.sqrt_sq hb.le]
  have hv₂:var b χ p h=(b*g)^2:=by rw [←he,Real.sq_sqrt hvar.le]
  have ho:o=VisitTerminalMarkedBayes.center b h z+Real.sqrt (var b χ p h) • x.2.2:=by
    change x.2.1 (b • (e+h • (e-l)))+(b*g) • x.2.2=_
    rw [map_smul,map_add,map_smul,he];rfl
  have hspeed:dvar b χ h/(2*Real.sqrt (var b χ p h))=-(b*χ*h)/g:=by
    rw [he];unfold dvar;field_simp [hb.ne',hg.ne']
  refine ⟨?_,?_⟩
  · rw [ho,vel_read z _ hvar,hspeed]
    change b • x.2.1 (e-l)+_=x.2.1 (b • (e-l))+_;rw [map_smul];rfl
  · rw [ho]
    change (var b χ p h)⁻¹ • (VisitTerminalMarkedBayes.center b h z-(VisitTerminalMarkedBayes.center b h z+Real.sqrt (var b χ p h) • x.2.2)) = -(b*g)⁻¹ • x.2.2
    rw [sub_add_cancel_left,he,smul_neg,smul_smul,←neg_smul,hv₂]
    congr 1
    field_simp [hb.ne',hg.ne']
end
end ColdStartV13.VisitTerminalGaussianImpulse
#print axioms ColdStartV13.VisitTerminalGaussianImpulse.same
namespace ColdStartV13.VisitTerminalCommonHVersion
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalWeakMarks
open ColdStartV13.VisitTerminalStrongMom ColdStartV13.VisitTerminalKernelContinuity
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 750000
/-- Compare C(h) as a scalar at EACH physical h. This uses strong conditional
equalities at that h only; no common conull state set for uncountably many h
is asserted. Thus the scalar integrals have the same endpoint derivatives. -/
theorem scalar {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hm:HasMoment μ)
    (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hp₀:∀z,0<f z)
    (h4:fourth μ f≠⊤) (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) {p:ℝ} (hp:10≤p)
    (q:Space d) (J:Space d→ℝ):
    let ν:=tapeLaw μ
    let l:=ldir η
    let e:=act η
    let χ:=(rho η)⁻¹^2
    let b:=gain p
    let r:=path l e χ p
    let T:=fun h=>read (S:=Space d) (E:=Space d) (ncol η i) (r h)
    let mO:=fun h=>(inferInstance:MeasurableSpace (O d)).comap (T h)
    let U:=fun x:Tape (Space d) (C m) (Space d)=>fderiv ℝ (Real.log ∘ oldDen f) (old x) (q,0)+J x.1
    let W:=fun h x=>b*(source (oldDen f) x q l+(1+h)*source (oldDen f) x q (e-l))
    let K:=fun h (x:Tape (Space d) (C m) (Space d))=>inner ℝ q (line (r h) x)+
      inner ℝ q (sp b χ p h (x.2.1 e,x.2.1 (e-l)) (line (r h) x))
    EqOn (fun h=>∫x,ν[U | mO h] x*ν[W h | mO h] x/b ∂ν)
      (fun h=>∫x,ν[U | mO h] x*ν[K h | mO h] x/b ∂ν) (Icc 0 (1/p)) := by
  intro ν l e χ b r T mO U W K h hh
  have hpp:0<p:=by linarith
  have hH:h≤1/10:=hh.2.trans ((div_le_div_iff₀ hpp (by norm_num:0<(10:ℝ))).2 (by linarith))
  have hW:h*(p+2)≤3/2:=by
    have ha:h*p≤1:=(le_div_iff₀ hpp).1 hh.2
    nlinarith only [ha,hH]
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have hv:=VisitTerminalJointFactor.usable hχ hχ' hh.1 hH hp hW
  let normal:=fun x:Tape (Space d) (C m) (Space d)=>inner ℝ q (line (r h) x)-(r h).2⁻¹*inner ℝ q x.2.2
  have he:K h=normal:=by
    funext x
    rw [show K h x=inner ℝ q (line (r h) x)+inner ℝ q (sp b χ p h (x.2.1 e,x.2.1 (e-l)) (line (r h) x)) from rfl,
      (VisitTerminalGaussianImpulse.same x e l hpp hv).2,real_inner_smul_right]
    dsimp only [normal];ring
  have hc:=VisitTerminalStrongMom.momentum μ hm f hμ hf hp₀ h4 η i hη hh.1 hH hp hW q
  change ν[W h | mO h]=ᵐ[ν] ν[normal | mO h] at hc
  change (∫x,ν[U | mO h] x*ν[W h | mO h] x/b ∂ν)=∫x,ν[U | mO h] x*ν[K h | mO h] x/b ∂ν
  rw [he]
  exact integral_congr_ae (hc.mono fun x hx=>by dsimp only;rw [hx])
end
end ColdStartV13.VisitTerminalCommonHVersion
#print axioms ColdStartV13.VisitTerminalCommonHVersion.scalar
namespace ColdStartV13.VisitTerminalPhysicalCommutator
open MeasureTheory
open ColdStartV13.VisitTerminalTwoMomentumAdjoints
open ColdStartV13.RelativeDeBruijn
noncomputable section
set_option maxHeartbeats 700000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem regular (f:E→ℝ) (hf:ContDiff ℝ 2 f) (q:E):ContDiff ℝ 1 (d f q):=
  (ContinuousLinearMap.apply ℝ ℝ q).contDiff.comp (hf.fderiv_right (m:=1) (by norm_num))
theorem twice (f:E→ℝ)(hf:ContDiff ℝ 2 f)(q r x:E):d (d f q) r x=d (d f r) q x := by
  have h:(Differentiable ℝ (fderiv ℝ f)):=(hf.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have eq(a b:E):d (d f a) b x=fderiv ℝ (fderiv ℝ f) x b a:=by
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ a) ∘ fderiv ℝ f) x b=_
    rw [((ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x (h x).hasFDerivAt).fderiv]
    rfl
  rw [eq,eq]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
/-- Commute a physical observed coordinate derivative through the **normalized**
Gaussian divergence. The logarithmic marginal Hessian is retained, with its exact
sign, and is canceled only after the true mixed-flux adjoints are transferred. -/
theorem mixed (p V:E→ℝ) (hp:ContDiff ℝ 2 p) (hpos:∀x,0<p x) (hV:ContDiff ℝ 2 V) (i j x:E):
    d (delta p V j) i x=delta p (d V i) j x-d (d (Real.log ∘ p) i) j x*V x := by
  let s:=Real.log ∘ p
  have hs:ContDiff ℝ 2 s:=hp.log (fun x=>(hpos x).ne')
  have hj:=((regular s hs j).differentiable_one x).hasFDerivAt
  have hv:=(hV.differentiable (by norm_num) x).hasFDerivAt
  have hd:=((regular V hV j).differentiable_one x).hasFDerivAt
  have hE:HasFDerivAt (delta p V j) _ x:=(hj.neg.mul hv).sub hd
  change fderiv ℝ (delta p V j) x i=_
  rw [hE.fderiv]
  change -(d s j x)*d V i x+V x*(-d (d s j) i x)-d (d V j) i x=_
  rw [twice s hs j i x,twice V hV j i x]
  unfold delta
  change _= -(d s j x)*d V i x-d (d V i) j x-_;ring

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
/-- Once the physical unmarked and U-marked conditional flows are in conservative
form δ_j V_j and δ_j H_j, this is their exact scalar mixed-pairing derivative integral.
No position Hessian or uniform-in-(Y,N) estimate is used. -/
theorem integrate (m:Measure E) [m.IsAddHaarMeasure] (p u H V:E→ℝ) (i j:E)
    (hp:ContDiff ℝ 2 p) (hpos:∀o,0<p o) (hV:ContDiff ℝ 2 V) (hu:Differentiable ℝ u) (hH:Differentiable ℝ H):
    let s:=d (Real.log ∘ p) i
    let w:=fun o:E=>inner ℝ i o+s o
    let μ:=densityLaw m p
    paid μ p w H j→paid μ p u (d V i) j→Integrable (fun x=>u x*d s j x*V x) μ →
       (∫x,w x*delta p H j x+u x*d (delta p V j) i x ∂μ)=
       ∫x,inner ℝ i j*u x*V x+d w j x*(H x-u x*V x)+d u j x*d V i x ∂μ := by
  intro s w μ hw ha hc
  have hS:=regular (Real.log ∘ p) (hp.log (fun x=>(hpos x).ne')) i
  have H₀:=physical m p u s H (d V i) V i j (hp.differentiable (by norm_num)) hpos hu
    hS.differentiable_one hH (regular V hV i).differentiable_one hw ha hc
  apply Eq.trans _ H₀
  apply integral_congr_ae (ae_of_all _ (fun x=>?_))
  dsimp only
  rw [mixed p V hp hpos hV i j x];dsimp only [s];ring
end
end ColdStartV13.VisitTerminalPhysicalCommutator
#print axioms ColdStartV13.VisitTerminalPhysicalCommutator.integrate
namespace ColdStartV13.VisitTerminalConservativeMarks
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalOutputCovariance
noncomputable section
set_option maxHeartbeats 750000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
theorem num_linear (μ:Measure A) (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h)
    (F T:A→ℝ) (mF:Measurable F) (mT:Measurable T) (iF:Integrable F μ) (iT:Integrable T μ)
    (o:E) (c:ℝ) :
    num μ R b χ p h o (fun a=>T a+c*F a)=num μ R b χ p h o T+c*num μ R b χ p h o F := by
  let W:=fun a=>w b χ p h (R a) o
  have mw:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
  have hi (G:A→ℝ)(mg:Measurable G)(ig:Integrable G μ):Integrable (fun a=>W a*G a) μ:=
    ig.bdd_mul mw.aestronglyMeasurable (c:=1) (ae_of_all _ (fun a=>by
      rw [Real.norm_of_nonneg (pos _ _ _ _ _ _).le];exact le_one hv _ _))
  change (∫a,W a*(T a+c*F a) ∂μ)=(∫a,W a*T a ∂μ)+c*∫a,W a*F a ∂μ
  rw [←integral_const_mul,←integral_add (hi T mT iT) ((hi F mF iF).const_mul c)]
  exact integral_congr_ae (ae_of_all _ (fun a=>by dsimp only;ring))

omit [FiniteDimensional ℝ E] in
/-- Exact coordinate derivative of the *marked conservative flux* numerator.
F=1 or F=U; T is F times the o-independent part of V_j. -/
theorem flux (μ:Measure A) (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h)
    (F T:A→ℝ) (mF:Measurable F) (mT:Measurable T) (iF:Integrable F μ) (iT:Integrable T μ)
    (o i j:E) (c:ℝ):
    let path:=fun t:ℝ=>o+t • i
    let P:=num μ R b χ p h o
    let S:=fun a=>inner ℝ (sp b χ p h (R a) o) i
    HasDerivAt (fun t=>num μ R b χ p h (path t) (fun a=>T a+c*inner ℝ j (path t)*F a))
      (P (fun a=>T a*S a)+c*inner ℝ j i*P F+c*inner ℝ j o*P (fun a=>F a*S a)) 0 := by
  intro path P S
  have ht:HasDerivAt path i 0:=by simpa only [id_eq,one_smul,path] using (((hasDerivAt_id (0:ℝ)).smul_const i).const_add o)
  have hT:=num_O μ R hR hv T mT iT o i 0
  have hF:=num_O μ R hR hv F mF iF o i 0
  dsimp only at hT hF
  simp only [zero_smul,add_zero] at hT hF
  have he:(fun t=>num μ R b χ p h (path t) (fun a=>T a+c*inner ℝ j (path t)*F a))=
      fun t=>num μ R b χ p h (path t) T+c*inner ℝ j (path t)*num μ R b χ p h (path t) F:=
    funext (fun t=>num_linear μ R hR hv F T mF mT iF iT (path t) _)
  rw [he]
  apply (hT.add ((((innerSL ℝ j).hasFDerivAt.comp_hasDerivAt 0 ht).const_mul c).mul hF)).congr_deriv
  dsimp only [path,P,S,Function.comp_apply,innerSL_apply_apply];simp only [zero_smul,add_zero];ring
end
end ColdStartV13.VisitTerminalConservativeMarks
#print axioms ColdStartV13.VisitTerminalConservativeMarks.flux
namespace ColdStartV13.VisitTerminalAllOutputJets
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.HeatEquation ColdStartV13.HeatSpatialJets ColdStartV13.PosteriorMixedJets
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 760000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
theorem finite (P:Measure E) [IsFiniteMeasure P] {v:ℝ} (hv:0<v) (k:ℕ):
    ContDiff ℝ (k:WithTop ℕ∞) (normalizer P v) := by
  by_cases hp:P=0
  · subst P
    have he:normalizer (0:Measure E) v=fun _=>0:=by funext o;unfold normalizer;rw [integral_zero_measure]
    rw [he];exact contDiff_const
  let :NeZero P:=⟨hp⟩
  let Q:=(P univ)⁻¹ • P
  let :IsProbabilityMeasure Q:=inferInstanceAs (IsProbabilityMeasure ((P univ)⁻¹ • P))
  have hreg:ContDiff ℝ (k:WithTop ℕ∞) (normalizer Q v):=by
    have he:spatialMoment Q v Observable.one=normalizer Q v:=by
      funext o;unfold spatialMoment normalizer;exact integral_congr_ae (ae_of_all _ (fun _=>mul_one _))
    exact he ▸ (spatialMoment_contDiff_nat Q hv k Observable.one)
  have hr:P=(P univ) • Q:=by dsimp only [Q];rw [smul_smul,ENNReal.mul_inv_cancel (NeZero.ne _) (measure_ne_top _ _),one_smul]
  have he:normalizer P v=fun o=>(P univ).toReal*normalizer Q v o:=by
    funext o
    calc
      _ = (∫x,weight v o x ∂(P univ) • Q):=congrArg (fun M:Measure E=>∫x,weight v o x ∂M) hr
      _ =_:=integral_smul_measure _ _
  rw [he];exact contDiff_const.mul hreg

/-- All observed-momentum derivatives of the original posterior marked numerator exist
even for a signed unbounded old mark: reweight the raw prior (not merely its mean). -/
theorem marked (μ:Measure A) (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h)
    (Z:A→ℝ) (mZ:Measurable Z) (iZ:Integrable Z μ) (k:ℕ):
    ContDiff ℝ (k:WithTop ℕ∞) (fun o=>num μ R b χ p h o Z) := by
  let X:=fun a=>VisitTerminalMarkedBayes.center b h (R a)
  have mX:Measurable X:=by dsimp [X,VisitTerminalMarkedBayes.center];fun_prop
  let val:=fun o a=>w b χ p h (R a) o
  have mv(o:E):Measurable (val o):=by dsimp [val,w,VisitTerminalRowLikelihood.residual];fun_prop
  have wi (F:A→ℝ) (mF:Measurable F) (iF:Integrable F μ) (o:E):Integrable (fun a=>val o a*F a) μ:=
    iF.norm.mono' ((mv o).mul mF).aestronglyMeasurable (ae_of_all _ (fun a=>by
      rw [norm_mul,Real.norm_of_nonneg (pos _ _ _ _ _ _).le]
      exact mul_le_of_le_one_left (norm_nonneg _) (le_one hv _ _)))
  have positive (F:A→ℝ) (mF:Measurable F) (iF:Integrable F μ) (hF:∀a,0≤F a):
      ContDiff ℝ (k:WithTop ℕ∞) (fun o=>num μ R b χ p h o F) := by
    let ν:=μ.withDensity (ENNReal.ofReal ∘ F)
    let :IsFiniteMeasure ν:=isFiniteMeasure_withDensity_ofReal iF.2
    have he:(fun o=>num μ R b χ p h o F)=normalizer (ν.map X) (var b χ p h):=by
      funext o
      unfold normalizer
      rw [integral_map mX.aemeasurable (show AEStronglyMeasurable (weight (var b χ p h) o) (ν.map X) by unfold weight;fun_prop)]
      change _=∫a,weight (var b χ p h) o (X a) ∂μ.withDensity (fun a=>ENNReal.ofReal (F a))
      rw [integral_withDensity_eq_integral_toReal_smul mF.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top))]
      apply integral_congr_ae (ae_of_all _ (fun a=>?_))
      change val o a*F a=(ENNReal.ofReal (F a)).toReal*val o a
      rw [ENNReal.toReal_ofReal (hF a),mul_comm]
    rw [he]
    exact finite _ hv k
  let G:=fun a=>Z a+|Z a|
  let H:=fun a=>|Z a|
  have mg:Measurable G:=mZ.add (continuous_abs.measurable.comp mZ)
  have ig:Integrable G μ:=iZ.add iZ.abs
  have eg:(fun o=>num μ R b χ p h o Z)=(fun o=>num μ R b χ p h o G)-(fun o=>num μ R b χ p h o H):=by
    funext o
    change (∫a,val o a*Z a ∂μ)=(∫a,val o a*G a ∂μ)-(∫a,val o a*H a ∂μ)
    rw [←integral_sub (wi G mg ig o) (wi H (continuous_abs.measurable.comp mZ) iZ.abs o)]
    exact integral_congr_ae (ae_of_all _ (fun a=>by dsimp [G,H];ring))
  rw [eg]
  exact (positive G mg ig (fun a=>(neg_le_abs (Z a)) |> (fun hz=>by dsimp [G];linarith))).sub (positive H (continuous_abs.measurable.comp mZ) iZ.abs (fun a=>abs_nonneg _))

theorem posterior (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h)
    (Z:A→ℝ) (mZ:Measurable Z) (iZ:Integrable Z μ) (k:ℕ):
    ContDiff ℝ (k:WithTop ℕ∞) (fun o=>post μ R b χ p h o Z) :=
  (marked μ R hR hv Z mZ iZ k).div (marked μ R hR hv (fun _=>1) measurable_const (integrable_const _) k)
    (fun o=>(denom R hR hv o).ne')
end
end ColdStartV13.VisitTerminalAllOutputJets
#print axioms ColdStartV13.VisitTerminalAllOutputJets.posterior
