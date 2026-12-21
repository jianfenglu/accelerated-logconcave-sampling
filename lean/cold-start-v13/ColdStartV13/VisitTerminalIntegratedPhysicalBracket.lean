import ColdStartV13.VisitTerminalActualMixedAdjoints
namespace ColdStartV13.VisitTerminalIntegratedPhysicalBracket
open MeasureTheory ProbabilityTheory Real
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open ColdStartV13.VisitTerminalPaidField ColdStartV13.VisitTerminalPaidPhysical ColdStartV13.VisitTerminalKernelContinuity
open ColdStartV13.VisitTerminalPairedRow ColdStartV13.VisitTerminalTwoMomentumAdjoints
open ColdStartV13.VisitTerminalActualScalarTransport ColdStartV13.VisitTerminalPosteriorMixedMass
open ColdStartV13.VisitTerminalNativeConservativeMass
open ColdStartV13.VisitTerminalPairedConservativeAdjoint ColdStartV13.RelativeDeBruijn
open ColdStartV13.HeatEquation (prefactor)
noncomputable section
set_option maxHeartbeats 850000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable (μ:Measure A)[IsProbabilityMeasure μ](R:A→E×E)(hR:Measurable R){b χ p h:ℝ}
include hR in
theorem true_normal (hv:0<var b χ p h)(i o:E):
    d (Real.log ∘ dens μ R b χ p h) i o=normal μ R b χ p h i o:=by
  let v:=var b χ p h
  let N:=num μ R b χ p h o (fun _=>1)
  let M:=num μ R b χ p h o (fun a=>inner ℝ (sp b χ p h (R a) o) i)
  have hN:0<N:=denom R hR hv o
  have hp:=density μ R hR hv 1
  let T:=fun t:ℝ=>o+t • i
  have hT:HasDerivAt T i 0:=by simpa only [T,id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const i).const_add o)
  have ht:T 0=o:=by simp [T]
  have hJ:HasDerivAt (fun t=>num μ R b χ p h (T t) (fun _=>1)) M 0:=by
    simpa only [T,M,zero_smul,add_zero,one_mul] using VisitTerminalOutputCovariance.num_O μ R hR hv (fun _=>1) measurable_const (integrable_const _) o i 0
  have H:=(hJ.const_mul (prefactor E v)).log (show prefactor E v*num μ R b χ p h (T 0) (fun _=>1)≠0 by rw [ht];exact (hp.2.1 o).ne')
  have hF:HasFDerivAt (Real.log ∘ dens μ R b χ p h) (fderiv ℝ (Real.log ∘ dens μ R b χ p h) o) (T 0):=by
    rw [ht];exact (((hp.1.log (fun o=>(hp.2.1 o).ne')).differentiable_one) o).hasFDerivAt
  have a:=(hF.comp_hasDerivAt (0:ℝ) hT).unique H
  change fderiv ℝ (Real.log ∘ dens μ R b χ p h) o i=_ at a
  change fderiv ℝ (Real.log ∘ dens μ R b χ p h) o i = M/N
  rw [a,ht]
  have hr:0<prefactor E v:=by unfold prefactor;positivity
  dsimp only [N];field_simp [hr.ne',hN.ne']
include hR in
theorem physical {ι:Type*}[Fintype ι](B:OrthonormalBasis ι ℝ E)
    (U:A→ℝ)(mU:Measurable U)(hU:All μ U)(iU:Integrable (fun a=>(1+‖R a‖)^2*|U a|) μ)
    (iR:Integrable (fun a=>(1+‖R a‖)^2) μ)
    (hX:∀i,All μ (input b h R i))(hV:∀j:ι,All μ (slope (b:=b) (χ:=χ) (p:=p) (h:=h) R (B j)))
    (hv:0<var b χ p h)(i:E):
    let p₀:=dens μ R b χ p h
    let u:=fun x=>post μ R b χ p h x U
    let v:=fun j:ι=>curr (b:=b) (χ:=χ) (p:=p) (h:=h) μ R (fun _=>1) (B j)
    let H:=fun j:ι=>curr (b:=b) (χ:=χ) (p:=p) (h:=h) μ R U (B j)
    let w:=fun x=>inner ℝ i x+d (Real.log ∘ p₀) i x
    let ν:=observation μ R b χ p h
    (∫o:E,deriv (fun t:ℝ=>mass μ R U b χ p t o*(inner ℝ i o+normal μ R b χ p t i o)) h)=
      ∫o,∑j,(inner ℝ i (B j)*u o*v j o+d w (B j) o*(H j o-u o*v j o)+d u (B j) o*d (v j) i o) ∂ν:=by
  intro p₀ u v H w ν
  have pos:=position μ R hR hv hX
  have fu:Field μ R b χ p h u:=.kept U mU hU
  have fv(j:ι):Field μ R b χ p h (v j):=current_field μ R hR hv _ measurable_const (fun _=>memLp_const _) (B j) (hV j)
  have fH(j:ι):Field μ R b χ p h (H j):=current_field μ R hR hv _ mU hU (B j) (hV j)
  have fw:Field μ R b χ p h w:=by
    have H':w=(fun o=>inner ℝ o i+d (Real.log ∘ p₀) i o):=funext (fun o=>congrArg (fun r=>r+d (Real.log ∘ p₀) i o) (real_inner_comm ..))
    rw [H'];exact .add (.coord _) (pos i)
  have adj (G:E→ℝ)(fg:Field μ R b χ p h G)(j:E):Field μ R b χ p h (delta p₀ G j):=by
    have H':delta p₀ G j=(fun x=>(-d (Real.log ∘ p₀) j x)*G x-d G j x):=rfl
    rw [H'];exact field_sub (.mul (field_neg (pos j)) fg) (closed hR hv hX fg j)
  let left:=fun j:ι=>fun o:E=>w o*delta p₀ (H j) (B j) o+u o*d (delta p₀ (v j) (B j)) i o
  let right:=fun j:ι=>fun o:E=>inner ℝ i (B j)*u o*v j o+d w (B j) o*(H j o-u o*v j o)+d u (B j) o*d (v j) i o
  have l(j:ι):Integrable (left j) ν:=one (moments hR hv hX (.add (.mul fw (adj _ (fH j) _)) (.mul fu (closed hR hv hX (adj _ (fv j) _) i))))
  have r(j:ι):Integrable (right j) ν:=one (moments hR hv hX (.add (.add (.mul (.mul (.cnst _) fu) (fv j)) (.mul (closed hR hv hX fw _) (field_sub (fH j) (.mul fu (fv j))))) (.mul (closed hR hv hX fu _) (closed hR hv hX (fv j) i))))
  have point(o:E):deriv (fun t:ℝ=>mass μ R U b χ p t o*(inner ℝ i o+normal μ R b χ p t i o)) h=p₀ o*∑j,left j o:=by
    have hb:=(VisitTerminalPairedConservativeAdjoint.physical μ R hR B U mU hU iU iR hX hV hv i o).deriv
    simpa only [left,w,p₀,H,u,v,true_normal μ R hR hv] using hb
  have e(j:ι):(∫o,left j o ∂ν)=∫o,right j o ∂ν:=VisitTerminalPaidPhysical.actual μ R hR hv hX U mU hU i (B j) (hV j)
  have conv (G:E→ℝ):(∫o,p₀ o*G o)=∫o,G o ∂ν:=by
    obtain ⟨hd,hp,hν⟩:=density μ R hR hv 1
    change _=∫o,G o ∂observation μ R b χ p h
    rw [hν];unfold densityLaw
    rw [integral_withDensity_eq_integral_toReal_smul hd.continuous.measurable.ennreal_ofReal (ae_of_all _ (fun _=>ENNReal.ofReal_lt_top)) G]
    exact integral_congr_ae (ae_of_all _ (fun o=>by change _=(ENNReal.ofReal (p₀ o)).toReal*_;rw [ENNReal.toReal_ofReal (hp o).le]))
  simp_rw [point]
  rw [conv,integral_finsetSum _ (fun j _=>l j)]
  change _=∫o,∑j,right j o ∂ν
  rw [integral_finsetSum _ (fun j _=>r j)];exact Finset.sum_congr rfl (fun j _=>e j)
end
end ColdStartV13.VisitTerminalIntegratedPhysicalBracket
#print axioms ColdStartV13.VisitTerminalIntegratedPhysicalBracket.physical

