import ColdStartV13.VisitTerminalActualScalarFlux
import ColdStartV13.VisitTerminalFixedImpulseMix
set_option maxHeartbeats 780000
namespace ColdStartV13.VisitTerminalNativeConservativeMass
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalPairedRow
open ColdStartV13.VisitTerminalConservativeMarks
open ColdStartV13.HeatEquation (prefactor)
open private prefactor_time_hasDerivAt from ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 760000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
def mass (μ:Measure A) (R:A→E×E) (F:A→ℝ) (b χ p h:ℝ) (o:E):=
 prefactor E (var b χ p h)*num μ R b χ p h o F
def current (μ:Measure A) (R:A→E×E) (F:A→ℝ) (b χ p h:ℝ) (j o:E):=
 mass μ R (fun a=>F a*inner ℝ j (vel b χ p h (R a) o)) b χ p h o
def spatial (μ:Measure A) (R:A→E×E) (F:A→ℝ) (b χ p h:ℝ) (i j o:E):=
 num μ R b χ p h o (fun a=>F a*(inner ℝ (sp b χ p h (R a) o) i*inner ℝ j (vel b χ p h (R a) o)+
   (dvar b χ h/(2*var b χ p h))*inner ℝ j i))
def pivot (b χ p h:ℝ)(j:E)(z:E×E):=inner ℝ j (b • z.2)-
  (dvar b χ h/(2*var b χ p h))*inner ℝ j (center b h z)
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem velocity (b χ p h:ℝ)(j o:E)(z:E×E):
    inner ℝ j (vel b χ p h z o)=pivot b χ p h j z+(dvar b χ h/(2*var b χ p h))*inner ℝ j o:=by
  simp only [vel,pivot,inner_add_right,real_inner_smul_right,inner_sub_right];ring
theorem pay (μ:Measure A)(R:A→E×E)(hR:Measurable R)(F:A→ℝ)(mF:Measurable F)
    (hi:Integrable (fun a=>(1+‖R a‖)^2*|F a|) μ) (b χ p h:ℝ)(j:E):
    Integrable F μ ∧ Integrable (fun a=>F a*pivot b χ p h j (R a)) μ:=by
  let c:=dvar b χ h/(2*var b χ p h)
  let k:=‖j‖*|b|+|c| * ‖j‖*|b| * (1+|h|)
  have hC(z:E×E):‖center b h z‖≤|b| * ((1+|h|)*‖z‖):=by
    change ‖b • (z.1+h • z.2)‖≤_
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul]
    exact add_le_add (norm_fst_le z) (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg _))
  have hT(z:E×E):|pivot b χ p h j z|≤k*‖z‖:=by
    have hu:=abs_real_inner_le_norm j (b • z.2)
    rw [norm_smul,Real.norm_eq_abs] at hu
    have hA:|inner ℝ j (b • z.2)|≤‖j‖*(|b| * ‖z‖):=hu.trans (by gcongr;exact norm_snd_le z)
    have hB:= (abs_real_inner_le_norm j (center b h z)).trans (mul_le_mul_of_nonneg_left (hC z) (norm_nonneg j))
    calc
      _≤|inner ℝ j (b • z.2)|+|c*inner ℝ j (center b h z)|:=abs_sub _ _
      _≤‖j‖*(|b| * ‖z‖)+|c| * (‖j‖*(|b| * ((1+|h|)*‖z‖))):=by rw [abs_mul];gcongr
      _=k*‖z‖:=by dsimp [k];ring
  constructor
  · exact hi.mono' mF.aestronglyMeasurable (ae_of_all _ (fun a=>by
      rw [Real.norm_eq_abs];exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (R a)]))))
  · have hk:0≤k:=by dsimp [k];positivity
    have hm:Measurable (fun a=>F a*pivot b χ p h j (R a)):=by unfold pivot center;fun_prop
    refine (hi.const_mul k).mono' hm.aestronglyMeasurable (ae_of_all _ (fun a=>?_))
    rw [Real.norm_eq_abs,abs_mul]
    calc
      _≤|F a| * (k*‖R a‖):=mul_le_mul_of_nonneg_left (hT _) (abs_nonneg _)
      _≤|F a| * (k*(1+‖R a‖)^2):=by gcongr;nlinarith only [norm_nonneg (R a),sq_nonneg ‖R a‖]
      _=k*((1+‖R a‖)^2*|F a|):=by ring

theorem axis (μ:Measure A)(R:A→E×E)(hR:Measurable R)(F:A→ℝ)(mF:Measurable F)
    (hi:Integrable (fun a=>(1+‖R a‖)^2*|F a|) μ) {b χ p h:ℝ}(hv:0<var b χ p h)(i j o:E):
    HasDerivAt (fun t:ℝ=>current μ R F b χ p h j (o+t • i))
      (prefactor E (var b χ p h)*spatial μ R F b χ p h i j o) 0 ∧
    Integrable (fun a=>w b χ p h (R a) o*(F a*(inner ℝ (sp b χ p h (R a) o) i*inner ℝ j (vel b χ p h (R a) o)+
      (dvar b χ h/(2*var b χ p h))*inner ℝ j i))) μ:=by
  let c:=dvar b χ h/(2*var b χ p h)
  let S:=fun a=>inner ℝ (sp b χ p h (R a) o) i
  let W:=fun a=>w b χ p h (R a) o
  let T:=fun a=>F a*pivot b χ p h j (R a)
  let V:=fun a=>inner ℝ j (vel b χ p h (R a) o)
  let P:=num μ R b χ p h o
  obtain ⟨iF,iT⟩:=pay μ R hR F mF hi b χ p h j
  have mT:Measurable T:=by dsimp [T,pivot,center];fun_prop
  have mW:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
  have mS:Measurable S:=by dsimp [S,sp,VisitTerminalRowLikelihood.residual];fun_prop
  have weighted (Z:A→ℝ)(_mZ:Measurable Z)(iZ:Integrable Z μ):Integrable (fun a=>W a*(Z a*S a)) μ:=by
    have H:=iZ.bdd_mul (mW.mul mS).aestronglyMeasurable (c:=(1+2*var b χ p h)/(var b χ p h)*‖i‖)
       (ae_of_all _ (fun a=>O_bound (R a) o i hv))
    exact H.congr (ae_of_all _ (fun a=>by dsimp only [Pi.mul_apply];ring))
  have h1:=weighted T mT iT
  have h2:Integrable (fun a=>W a*F a) μ:=iF.bdd_mul mW.aestronglyMeasurable (c:=1)
    (ae_of_all _ (fun a=>by rw [Real.norm_of_nonneg (pos _ _ _ _ _ _).le];exact le_one hv _ _))
  have h3:=weighted F mF iF
  have algebra(a:A):W a*(F a*(S a*V a+c*inner ℝ j i))=
      (W a*(T a*S a)+(c*inner ℝ j i)*(W a*F a))+(c*inner ℝ j o)*(W a*(F a*S a)):=by
    dsimp only [V,T];rw [velocity];dsimp only [c];ring
  have he:spatial μ R F b χ p h i j o=P (fun a=>T a*S a)+(c*inner ℝ j i)*P F+(c*inner ℝ j o)*P (fun a=>F a*S a):=by
    change (∫a,W a*(F a*(S a*V a+c*inner ℝ j i)) ∂μ)=_
    simp_rw [algebra]
    have h12:Integrable (fun a=>W a*(T a*S a)+(c*inner ℝ j i)*(W a*F a)) μ:=h1.add (h2.const_mul _)
    rw [integral_add h12 (h3.const_mul (c*inner ℝ j o)),integral_add h1 (h2.const_mul (c*inner ℝ j i)),integral_const_mul,integral_const_mul]
    rfl
  constructor
  · have H:=flux μ R hR hv F T mF mT iF iT o i j c
    dsimp only at H
    rw [he]
    have eq(t:ℝ):current μ R F b χ p h j (o+t • i)=prefactor E (var b χ p h)*
        num μ R b χ p h (o+t • i) (fun a=>T a+c*inner ℝ j (o+t • i)*F a):=by
      unfold current mass
      congr 2
      funext a;rw [velocity];dsimp only [T,c];ring
    simp_rw [eq]
    exact H.const_mul _
  · exact ((h1.add (h2.const_mul _)).add (h3.const_mul _)).congr (ae_of_all _ (fun a=>(algebra a).symm))

/-- The actual signed U-mass (or probability for F=1) satisfies the h-continuity
equation with its true marked Gaussian currents, on every original fixed (Y,N)
fibre with finite original weighted moment. No PDE or spatial derivative assumption. -/
theorem conservative {ι:Type*} [Fintype ι] (B:OrthonormalBasis ι ℝ E)
    (μ:Measure A)(R:A→E×E)(hR:Measurable R)(F:A→ℝ)(mF:Measurable F)
    (hi:Integrable (fun a=>(1+‖R a‖)^2*|F a|) μ) {b χ p h:ℝ}(hv:0<var b χ p h)(o:E):
    HasDerivAt (fun t=>mass μ R F b χ p t o)
       (-(∑j,deriv (fun t:ℝ=>current μ R F b χ p h (B j) (o+t • B j)) 0)) h:=by
  let P:=prefactor E (var b χ p h)
  let c:=dvar b χ h/(2*var b χ p h)
  let W:=fun a=>w b χ p h (R a) o
  let S:=fun a=>sp b χ p h (R a) o
  let V:=fun a=>vel b χ p h (R a) o
  let d:ℝ:=Module.finrank ℝ E
  let Q:=fun a=>score b χ p h (R a) o
  let integrand:=fun j a=>W a*(F a*(inner ℝ (S a) (B j)*inner ℝ (B j) (V a)+c*inner ℝ (B j) (B j)))
  have ax:=fun j=>axis μ R hR F mF hi hv (B j) (B j) o
  have hdiv(j:ι):deriv (fun t:ℝ=>current μ R F b χ p h (B j) (o+t • B j)) 0=P*(∫a,integrand j a ∂μ):=(ax j).1.deriv
  have unit(j:ι):inner ℝ (B j) (B j)=1:=inner_self_eq_one_of_norm_eq_one (B.orthonormal.norm_eq_one j)
  have hsum(a:A):(∑j,integrand j a)=W a*F a*((-Q a)+d*c):=by
    dsimp only [integrand];simp_rw [unit,mul_one,←mul_assoc]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,B.sum_inner_mul_inner,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hb:=balance (R a) o hv
    change (Q a-d*dvar b χ h/(2*var b χ p h))+d*c+inner ℝ (S a) (V a)=0 at hb
    have H:inner ℝ (S a) (V a)= -Q a:=by dsimp only [c] at hb;linear_combination (norm := ring_nf) hb
    rw [H];dsimp only [d];rw [Module.finrank_eq_card_basis B.toBasis]
  have ih:=num_deriv R hR hv o F mF hi
  have hp:HasDerivAt (fun t=>prefactor E (var b χ p t))
      ((-d/(2*var b χ p h)*P)*dvar b χ h) h:=(prefactor_time_hasDerivAt (E:=E) hv).comp h (variance_deriv b χ p h)
  apply (hp.mul ih).congr_deriv
  simp_rw [hdiv]
  have ej:(∑j,∫a,integrand j a ∂μ)=∫a,W a*F a*(-Q a+d*c) ∂μ:=
    (integral_finsetSum Finset.univ (f:=integrand) (fun j _=>(ax j).2)).symm.trans
      (integral_congr_ae (ae_of_all _ hsum))
  rw [←Finset.mul_sum,ej]
  have mW:Measurable W:=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
  have mQ:Measurable Q:=by dsimp [Q,score,VisitTerminalRowLikelihood.residual];fun_prop
  have iF:Integrable F μ:=(pay μ R hR F mF hi b χ p h o).1
  have iWF:Integrable (fun a=>W a*F a) μ:=iF.bdd_mul mW.aestronglyMeasurable (c:=1)
    (ae_of_all _ (fun a=>by rw [Real.norm_of_nonneg (pos _ _ _ _ _ _).le];exact le_one hv _ _))
  have iQ:Integrable (fun a=>(W a*Q a)*F a) μ:=by
    apply (hi.const_mul (coeff b χ p h o)).mono' ((mW.mul mQ).mul mF).aestronglyMeasurable
    exact ae_of_all _ (fun a=>by
      have hW:|W a|≤1:=by rw [abs_of_pos (pos _ _ _ _ _ _)];exact le_one hv _ _
      have hb:|Q a|≤coeff b χ p h o*(1+‖R a‖)^2:=(bound hv _ _).trans_eq (by unfold coeff;ring)
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      calc _≤|Q a| * |F a|:=mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hW) (abs_nonneg _)
           _≤(coeff b χ p h o*(1+‖R a‖)^2)*|F a|:=mul_le_mul_of_nonneg_right hb (abs_nonneg _)
           _=coeff b χ p h o*((1+‖R a‖)^2*|F a|):=by ring)
  have eq(a:A):W a*F a*(-Q a+d*c) = (d*c)*(W a*F a)-(W a*Q a)*F a:=by ring
  simp_rw [eq]
  rw [integral_sub (iWF.const_mul _) iQ,integral_const_mul]
  change ((-d/(2*var b χ p h)*P)*dvar b χ h)*(∫a,W a*F a ∂μ)+P*(∫a,(W a*Q a)*F a ∂μ)=_
  dsimp only [c];ring
end
end ColdStartV13.VisitTerminalNativeConservativeMass
#print axioms ColdStartV13.VisitTerminalNativeConservativeMass.conservative
namespace ColdStartV13.VisitTerminalGaussianMixedMass
open Real MeasureTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalPairedRow
noncomputable section
set_option maxHeartbeats 780000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- True ∂h∂o log Gaussian for arbitrary original (W,D); the same explicit mixed
mark is also ∂o(∂h log Gaussian), including both the moving-center and changing-
variance terms. The log normalizing prefactor is o-independent. -/
theorem cross (z:E×E) (o i:E) {b χ p h:ℝ} (hv:0<var b χ p h) :
    let S:=fun t o'=>inner ℝ (sp b χ p t z o') i
    let v:=var b χ p h
    let M:=inner ℝ (b • z.2) i/v-(dvar b χ h/v)*S h o
    HasDerivAt (fun t=>S t o) M h ∧
      HasDerivAt (fun a:ℝ=>score b χ p h z (o+a • i)) M 0 := by
  intro S v M
  let R:=fun t=>VisitTerminalRowLikelihood.residual b t z o
  have hR:HasDerivAt R (b • z.2) h:=by
    simpa only [R,VisitTerminalRowLikelihood.residual,one_smul,Pi.smul_apply,id_eq] using (((((hasDerivAt_id h).smul_const z.2).const_add z.1).const_smul b).sub_const o)
  have he:∀t, S t o=inner ℝ i (R t)/(var b χ p t):=by
    intro t;dsimp only [S,sp,R];rw [real_inner_smul_left,real_inner_comm (VisitTerminalRowLikelihood.residual _ _ _ _) i];ring
  have swap:inner ℝ (b • z.2) i=inner ℝ i (b • z.2):=real_inner_comm ..
  constructor
  · simp_rw [he]
    apply (((innerSL ℝ i).hasFDerivAt.comp_hasDerivAt h hR).div (variance_deriv b χ p h) hv.ne').congr_deriv
    dsimp only [M,Function.comp_apply,innerSL_apply_apply];rw [he,swap];change _=inner ℝ i (b • z.2)/v-dvar b χ h/v*(inner ℝ i (R h)/v)
    dsimp only [v];field_simp [hv.ne']
  · let A:=fun a:ℝ=>VisitTerminalRowLikelihood.residual b h z (o+a • i)
    have hr:HasDerivAt A (-i) 0:=by
      simpa only [A,VisitTerminalRowLikelihood.residual,one_smul,Pi.smul_apply,id_eq] using
        ((((hasDerivAt_id (0:ℝ)).smul_const i).const_add o).const_sub (b • (z.1+h • z.2)))
    have hs:=hr.inner ℝ (hasDerivAt_const (0:ℝ) (b • z.2))
    simp only [inner_zero_right,zero_add] at hs
    have H:=(((hs.neg.div_const v).add
      ((hr.norm_sq.mul_const (dvar b χ h)).div_const (2*v^2))))
    apply H.congr_deriv
    change -(inner ℝ (-i) (b • z.2))/v+(2*inner ℝ (A 0) (-i))*dvar b χ h/(2*v^2)=_
    have hx:A 0=R h:=by dsimp [A,R];rw [zero_smul,add_zero]
    rw [hx,inner_neg_left,inner_neg_right,neg_neg,←swap]
    simp only [M,S,sp,real_inner_smul_left];dsimp only [v,R]
    field_simp [hv.ne'];ring
end
end ColdStartV13.VisitTerminalGaussianMixedMass
#print axioms ColdStartV13.VisitTerminalGaussianMixedMass.cross
namespace ColdStartV13.VisitTerminalPosteriorMixedMass
open Real MeasureTheory ProbabilityTheory Set Filter
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalPairedRow
open ColdStartV13.VisitTerminalGaussianMixedMass
open scoped Topology
noncomputable section
set_option maxHeartbeats 800000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
def s (b χ p h:ℝ)(o i:E)(z:E×E):=inner ℝ (sp b χ p h z o) i
def m (b χ p h:ℝ)(o i:E)(z:E×E):=inner ℝ (b • z.2) i/(var b χ p h)-
    (dvar b χ h/(var b χ p h))*s b χ p h o i z
def k (b χ p h:ℝ)(o i:E)(z:E×E):=w b χ p h z o*(s b χ p h o i z*score b χ p h z o+m b χ p h o i z)
def cap (b χ p h:ℝ)(o i:E):=
    let v:=var b χ p h
    let K:=(1+2*v)/v*‖i‖
    K*coeff b χ p h o+|b| * ‖i‖/v+|dvar b χ h|/v*K
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem mixed_bound {b χ p h:ℝ}(hv:0<var b χ p h)(o i:E)(z:E×E):
    |k b χ p h o i z|≤cap b χ p h o i*(1+‖z‖)^2:=by
  let v:=var b χ p h
  let dv:=dvar b χ h
  let M:=(1+‖z‖)^2
  let K:=(1+2*v)/v*‖i‖
  let w₀:=w b χ p h z o
  let s₀:=s b χ p h o i z
  let Q:=score b χ p h z o
  let D:=inner ℝ (b • z.2) i
  have hS:|w₀*s₀|≤K:=O_bound z o i hv
  have hQ:|Q|≤coeff b χ p h o*M:=(bound hv z o).trans_eq (by dsimp [coeff,M];ring)
  have hD:|D|≤|b| * ‖i‖*‖z‖:=by
    have H:=abs_real_inner_le_norm (b • z.2) i
    rw [norm_smul,Real.norm_eq_abs] at H
    exact H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_snd_le z) (abs_nonneg b)) (norm_nonneg i)).trans_eq (by ring))
  have hW:|w₀|≤1:=by rw [abs_of_pos (pos _ _ _ _ _ _)];exact le_one hv _ _
  have hM:1≤M:=one_le_pow₀ (by linarith [norm_nonneg z])
  have hz:‖z‖≤M:=by dsimp [M];nlinarith only [norm_nonneg z,sq_nonneg ‖z‖]
  have hv':0<v:=hv
  have hk:0≤K:=by dsimp [K];positivity
  have hV:0≤|dv|/v:=by positivity
  have hC:0≤coeff b χ p h o:=by unfold coeff;positivity
  have he:k b χ p h o i z=(w₀*s₀)*Q+(w₀*D)/v-(dv/v)*(w₀*s₀):=by dsimp only [k,m,w₀,s₀,v,dv,Q,D];ring
  rw [he]
  calc
    _≤(|(w₀*s₀)*Q|+|(w₀*D)/v|)+|(dv/v)*(w₀*s₀)|:=(abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _≤(K*(coeff b χ p h o*M)+(|b| * ‖i‖*‖z‖)/v)+(|dv|/v)*K:=by
      rw [abs_mul (w₀*s₀) Q,abs_div (w₀*D) v,abs_mul w₀ D,abs_mul (dv/v) (w₀*s₀),abs_div dv v,abs_of_pos hv']
      apply add_le_add (add_le_add (mul_le_mul hS hQ (abs_nonneg _) hk) ?_) (mul_le_mul_of_nonneg_left hS hV)
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_left (abs_nonneg _) hW).trans hD) hv.le
    _≤(K*coeff b χ p h o)*M+(|b| * ‖i‖/v)*M+((|dv|/v)*K)*M:=by
      have h₁:K*(coeff b χ p h o*M)=(K*coeff b χ p h o)*M:=by ring
      have h₂:(|b| * ‖i‖*‖z‖)/v=(|b| * ‖i‖/v)*‖z‖:=by ring
      rw [h₁,h₂]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz (by positivity))) (le_mul_of_one_le_right (mul_nonneg hV hk) hM)
    _=cap b χ p h o i*M:=by dsimp only [cap,K,v,dv];ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem translate (f:E→ℝ)(o i:E)(t c:ℝ)
    (hc:HasDerivAt (fun a:ℝ=>f ((o+t • i)+a • i)) c 0):
    HasDerivAt (fun a:ℝ=>f (o+a • i)) c t:=by
  have hg:HasDerivAt (fun a:ℝ=>a-t) 1 t:=(hasDerivAt_id t).sub_const t
  have H:=hc.comp_of_eq t hg (sub_self t).symm
  have eq:((fun a:ℝ=>f ((o+t • i)+a • i)) ∘ fun a:ℝ=>a-t)=fun a:ℝ=>f (o+a • i):=by
    funext a;dsimp only [Function.comp_apply];rw [sub_smul];congr 1;abel
  rwa [eq,mul_one] at H

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem eq_h (z:E×E)(o i:E){b χ p h:ℝ}(hv:0<var b χ p h):
    HasDerivAt (fun t=>w b χ p t z o*s b χ p t o i z) (k b χ p h o i z) h:=by
  obtain ⟨H,_⟩:=cross z o i hv
  apply ((dot hv.ne' z o).mul H).congr_deriv
  dsimp only [k,m,s];ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem eq_o (z:E×E)(o i:E){b χ p h:ℝ}(hv:0<var b χ p h)(t:ℝ):
    let T:=fun a:ℝ=>o+a • i
    HasDerivAt (fun a=>w b χ p h z (T a)*score b χ p h z (T a)) (k b χ p h (T t) i z) t:=by
  intro T
  obtain ⟨_,H⟩:=cross z (T t) i hv
  apply ((O_weight z o i hv t).mul (translate (score b χ p h z) o i t _ H)).congr_deriv
  dsimp only [k,m,s];ring

theorem common (μ:Measure A)(R:A→E×E)(hR:Measurable R)
    (hi:Integrable (fun a=>(1+‖R a‖)^2) μ)
    {b χ p h:ℝ}(hv:0<var b χ p h)(o i:E):
    let z:=∫a,k b χ p h o i (R a) ∂μ
    HasDerivAt (fun t=>num μ R b χ p t o (fun a=>s b χ p t o i (R a))) z h ∧
    HasDerivAt (fun t:ℝ=>num μ R b χ p h (o+t • i) (fun a=>score b χ p h (R a) (o+t • i))) z 0:=by
  intro z
  let M:=fun a:A=>(1+‖R a‖)^2
  have mK(t:ℝ)(x:E):Measurable (fun a=>k b χ p t x i (R a)):=by
    dsimp [k,m,s,score,w,sp,VisitTerminalRowLikelihood.residual];fun_prop
  have mS(t:ℝ)(x:E):Measurable (fun a=>w b χ p t (R a) x*s b χ p t x i (R a)):=by
    dsimp [s,sp,w,VisitTerminalRowLikelihood.residual];fun_prop
  have mQ(t:ℝ)(x:E):Measurable (fun a=>w b χ p t (R a) x*score b χ p t (R a) x):=by
    dsimp [score,w,VisitTerminalRowLikelihood.residual];fun_prop
  have im:Integrable M μ:=hi
  have hz(a:A):1≤M a:=one_le_pow₀ (by linarith [norm_nonneg (R a)])
  let CS:=(1+2*var b χ p h)/(var b χ p h)*‖i‖
  have hCS:0≤CS:=by dsimp only [CS];positivity
  have iS:Integrable (fun a=>w b χ p h (R a) o*s b χ p h o i (R a)) μ:=by
    apply (hi.const_mul CS).mono' (mS h o).aestronglyMeasurable
    exact ae_of_all _ (fun a=>(O_bound (R a) o i hv).trans (le_mul_of_one_le_right hCS (hz a)))
  have iQ:Integrable (fun a=>w b χ p h (R a) o*score b χ p h (R a) o) μ:=by
    refine (im.const_mul (coeff b χ p h o)).mono' (mQ h o).aestronglyMeasurable (ae_of_all _ (fun a=>?_))
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pos _ _ _ _ _ _)]
    have Hb:|score b χ p h (R a) o|≤coeff b χ p h o*M a:=(bound hv _ _).trans_eq (by dsimp [coeff,M];ring)
    exact (mul_le_of_le_one_left (abs_nonneg _) (le_one hv _ _)).trans Hb
  constructor
  · let K:=fun t=>cap b χ p t o i
    let A₀:={t:ℝ | 0<var b χ p t ∧ K t<K h+1}
    have hC:ContinuousAt K h:=by dsimp only [K,cap,coeff,dvar,var] at *;fun_prop (disch := positivity)
    have hA:A₀∈𝓝 h:=((show Continuous (var b χ p) from by unfold var;fun_prop).continuousAt.tendsto.eventually_const_lt hv).and
      (hC.tendsto.eventually_lt_const (by linarith))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun t a=>w b χ p t (R a) o*s b χ p t o i (R a))
      (F':=fun t a=>k b χ p t o i (R a)) hA (.of_forall fun t=>(mS t o).aestronglyMeasurable) iS
      (mK h o).aestronglyMeasurable (ae_of_all _ (fun a t ht=>(mixed_bound ht.1 o i (R a)).trans
       (mul_le_mul_of_nonneg_right ht.2.le (sq_nonneg _)))) (hi.const_mul (K h+1))
       (ae_of_all _ (fun a t ht=>eq_h (R a) o i ht.1))).2
  · let T:=fun t:ℝ=>o+t • i
    let K:=fun t:ℝ=>cap b χ p h (T t) i
    have hC:ContinuousAt K 0:=by unfold K cap coeff T;fun_prop (disch := positivity)
    let A₀:={t:ℝ | K t<K 0+1}
    have hA:A₀∈𝓝 (0:ℝ):=hC.tendsto.eventually_lt_const (by linarith)
    have H:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=fun t a=>w b χ p h (R a) (T t)*score b χ p h (R a) (T t))
      (F':=fun t a=>k b χ p h (T t) i (R a)) hA (.of_forall fun t=>(mQ h (T t)).aestronglyMeasurable)
      (by simpa only [T,zero_smul,add_zero] using iQ) ((mK h (T 0)).aestronglyMeasurable)
      (ae_of_all _ (fun a t ht=>(mixed_bound hv (T t) i (R a)).trans
       (mul_le_mul_of_nonneg_right ht.le (sq_nonneg _)))) (hi.const_mul (K 0+1))
       (ae_of_all _ (fun a t _=>eq_o (R a) o i hv t))).2
    simpa only [num,T,zero_smul,add_zero,z] using H
end
end ColdStartV13.VisitTerminalPosteriorMixedMass
#print axioms ColdStartV13.VisitTerminalPosteriorMixedMass.common
namespace ColdStartV13.VisitTerminalActualScalarTransport
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalKernelContinuity ColdStartV13.VisitTerminalPairedRow
open ColdStartV13.VisitTerminalPosteriorMixedMass ColdStartV13.VisitTerminalNativeConservativeMass
open ColdStartV13.VisitTerminalOutputCovariance
open ColdStartV13.HeatEquation (prefactor)
open private prefactor_time_hasDerivAt from ColdStartV13.HeatEquation
noncomputable section
set_option maxHeartbeats 760000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
def normal (μ:Measure A) (R:A→E×E) (b χ p h:ℝ)(i o:E):=
 post μ R b χ p h o (fun a=>s b χ p h o i (R a))
def rate (μ:Measure A) (R:A→E×E) (b χ p h:ℝ)(o:E):=
 (-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h))+post μ R b χ p h o (fun a=>score b χ p h (R a) o)
theorem mass_time (μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(hR:Measurable R)
    (iR:Integrable (fun a=>(1+‖R a‖)^2) μ){b χ p h:ℝ}(hv:0<var b χ p h)(o:E):
    HasDerivAt (fun t=>dens μ R b χ p t o) (dens μ R b χ p h o*rate μ R b χ p h o) h:=by
  let N:=num μ R b χ p h o (fun _=>1)
  let S:=num μ R b χ p h o (fun a=>score b χ p h (R a) o)
  have hN:N≠0:=(denom R hR hv o).ne'
  have ht:=num_deriv R hR hv o (fun _=>1) measurable_const (by simpa using iR)
  have ht':HasDerivAt (fun t=>num μ R b χ p t o (fun _=>1)) S h:=by simpa only [S,num,point,mul_one] using ht
  have hp:=(prefactor_time_hasDerivAt (E:=E) hv).comp h (variance_deriv b χ p h)
  apply (hp.mul ht').congr_deriv
  change _ = (prefactor E (var b χ p h)*N)*(_+S/N)
  dsimp only [Function.comp_apply];field_simp [hN,hv.ne'];ring

theorem commute (μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(hR:Measurable R)
    (iR:Integrable (fun a=>(1+‖R a‖)^2) μ){b χ p h:ℝ}(hv:0<var b χ p h)(i o:E):
    HasDerivAt (fun t=>normal μ R b χ p t i o) (deriv (fun t:ℝ=>rate μ R b χ p h (o+t • i)) 0) h:=by
  let N:=num μ R b χ p h o (fun _=>1)
  let J:=num μ R b χ p h o (fun a=>s b χ p h o i (R a))
  let Q:=num μ R b χ p h o (fun a=>score b χ p h (R a) o)
  let K:=∫a,k b χ p h o i (R a) ∂μ
  have hN:N≠0:=(denom R hR hv o).ne'
  obtain ⟨hJ,hQ⟩:=common μ R hR iR hv o i
  have ht:=num_deriv R hR hv o (fun _=>1) measurable_const (by simpa using iR)
  have ht':HasDerivAt (fun t=>num μ R b χ p t o (fun _=>1)) Q h:=by simpa only [Q,num,point,mul_one] using ht
  have ho:=num_O μ R hR hv (fun _=>1) measurable_const (integrable_const _) o i 0
  have ho':HasDerivAt (fun t:ℝ=>num μ R b χ p h (o+t • i) (fun _=>1)) J 0:=by
    simpa only [J,s,zero_smul,add_zero,one_mul] using ho
  have hNt:num μ R b χ p h (o+(0:ℝ) • i) (fun _=>1)≠0:=by simpa only [zero_smul,add_zero] using hN
  have dQ:=((hQ.div ho' hNt).const_add (-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h))).deriv
  change deriv (fun t:ℝ=>rate μ R b χ p h (o+t • i)) 0= _ at dQ
  apply (hJ.div ht' hN).congr_deriv
  rw [dQ];simp only [zero_smul,add_zero];dsimp only [J,Q,N,s];ring

/-- Actual scalar h variation in conservative form on every physical fixed side:
the signed transport current and mixed density rate are computed, not assumed.
All derivatives are evaluated with the native canonical Gaussian read at this h. -/
theorem physical {ι:Type*}[Fintype ι](B:OrthonormalBasis ι ℝ E)
    (μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(hR:Measurable R)
    (U:A→ℝ)(mU:Measurable U) (iU:Integrable (fun a=>(1+‖R a‖)^2*|U a|) μ)
    (iR:Integrable (fun a=>(1+‖R a‖)^2) μ){b χ p h:ℝ}(hv:0<var b χ p h)(i o:E):
    let P:=fun t=>mass μ R U b χ p t o
    let W:=fun t=>inner ℝ i o+normal μ R b χ p t i o
    let D:=fun (j:ι) (x:E)=>deriv (fun t:ℝ=>current μ R (fun _=>1) b χ p h (B j) (x+t • B j)) 0
    let H:=∑j,deriv (fun t:ℝ=>current μ R U b χ p h (B j) (o+t • B j)) 0
    HasDerivAt (fun t=>P t*W t)
      ((-H)*W h+P h*(deriv (fun t:ℝ=>(-(∑j,D j (o+t • i)))/dens μ R b χ p h (o+t • i)) 0)) h:=by
  intro P W D H
  have hU:=conservative B μ R hR U mU iU hv o
  have hS:=(commute μ R hR iR hv i o).const_add (inner ℝ i o)
  have id(x:E):rate μ R b χ p h x=(-(∑j,D j x))/dens μ R b χ p h x:=by
    have hb:=conservative B μ R hR (fun _=>1) measurable_const (by simpa using iR) hv x
    have hm:=mass_time μ R hR iR hv x
    have e:dens μ R b χ p h x*rate μ R b χ p h x=-(∑j,D j x):=hm.unique hb
    have hpos:0<dens μ R b χ p h x:=mul_pos (by unfold prefactor;positivity) (denom R hR hv x)
    exact (eq_div_iff hpos.ne').2 ((mul_comm ..).trans e)
  apply (hU.mul hS).congr_deriv
  simp_rw [id]
  rfl
end
end ColdStartV13.VisitTerminalActualScalarTransport
#print axioms ColdStartV13.VisitTerminalActualScalarTransport.physical
