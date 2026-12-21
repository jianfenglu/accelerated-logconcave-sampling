import ColdStartV13.VisitTerminalPhysicalDerivative
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import ColdStartV13.Reuse.Samplinglib.RadonNikodym
import ColdStartV13.VisitTerminalActualHIntegration
import ColdStartV13.VisitNativeDensityIBP
import ColdStartV13.VisitTerminalEndpointFubini
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option maxHeartbeats 620000
namespace ColdStartV13.VisitTerminalWeakUniqueness
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff MeasureTheory ProbabilityTheory
noncomputable section
variable {A S:Type*} [MeasurableSpace A] [NormedAddCommGroup S] [NormedSpace ℝ S]
 [MeasurableSpace S] [BorelSpace S] [FiniteDimensional ℝ S]
/-- Compact joint tests identify actual conditional expectations on an arbitrary tape,
not only two abstract weak derivatives. -/
theorem strong (μ:Measure A) [IsProbabilityMeasure μ] (T:A→S) (hT:Measurable T) (F G:A→ℝ)
    (hF:Integrable F μ) (hG:Integrable G μ)
    (hh:∀φ:S→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
       (∫x,φ (T x)*F x ∂μ)=∫x,φ (T x)*G x ∂μ) :
    μ[F | (inferInstance:MeasurableSpace S).comap T] =ᵐ[μ] μ[G | (inferInstance:MeasurableSpace S).comap T] := by
  let H:=fun J:A→ℝ=>fun o:S=>∫z,z ∂condDistrib J T μ o
  have hm(J:A→ℝ):StronglyMeasurable (H J):=stronglyMeasurable_id.integral_kernel
  have hp(J:A→ℝ)(hJ:Integrable J μ):μ[J | (inferInstance:MeasurableSpace S).comap T]=ᵐ[μ] (H J ∘ T):=condExp_ae_eq_integral_condDistrib' hT hJ
  have hi(J:A→ℝ)(hJ:Integrable J μ):Integrable (H J) (μ.map T):=
    (integrable_map_measure (hm J).aestronglyMeasurable hT.aemeasurable).2 (integrable_condExp.congr (hp J hJ))
  have hEq:H F=ᵐ[μ.map T] H G := by
    apply ae_eq_of_integral_contDiff_smul_eq (hi F hF).locallyIntegrable (hi G hG).locallyIntegrable
    intro φ hφ hc
    obtain ⟨B,hB⟩:=hc.exists_bound_of_continuous hφ.continuous
    have HJ(J:A→ℝ)(hJ:Integrable J μ):(∫o,φ o • H J o ∂μ.map T)=∫x,φ (T x)*J x ∂μ:=by
      have hJI:Integrable (fun x=>φ (T x)*J x) μ:=
        hJ.bdd_mul (hφ.continuous.measurable.comp hT).aestronglyMeasurable (ae_of_all _ (fun x=>hB _))
      have hs:StronglyMeasurable[(inferInstance:MeasurableSpace S).comap T] (φ ∘ T):=hφ.continuous.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
      have ht:=integral_congr_ae (condExp_smul_of_aestronglyMeasurable_left hs.aestronglyMeasurable hJI hJ)
      rw [integral_condExp hT.comap_le] at ht
      rw [integral_map (f:=fun x:S=>φ x • H J x) hT.aemeasurable (hφ.continuous.stronglyMeasurable.smul (hm J)).aestronglyMeasurable]
      exact (integral_congr_ae ((hp J hJ).symm.mono (fun x hx=>congrArg (φ (T x)*·) hx))).trans ht.symm
    exact (HJ F hF).trans ((hh φ hφ hc).trans (HJ G hG).symm)
  exact (hp F hF).trans ((hT.quasiMeasurePreserving μ).ae_eq_comp hEq |>.trans (hp G hG).symm)
end
end ColdStartV13.VisitTerminalWeakUniqueness
#print axioms ColdStartV13.VisitTerminalWeakUniqueness.strong
namespace ColdStartV13.VisitTerminalStrongMom
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalWeakMarks
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 850000
abbrev E (d:ℕ):=Space d
abbrev O (d:ℕ):=E d×(E d×E d)
/-- Equality of actual conditional velocities (not just testing). -/
theorem velocity {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hm:HasMoment μ)
    (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hp₀:∀z,0<f z) (h4:fourth μ f≠⊤)
    (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128)
    {h p:ℝ} (hh:0≤h) (hh':h≤1/10) (hp:10≤p) (hW:h*(p+2)≤3/2) (q:Space d) :
    let law:=tapeLaw μ
    let l:=ldir η
    let e:=act η
    let χ:=(rho η)⁻¹^2
    let T:=read (S:=Space d) (E:=Space d) (ncol η i) (path l e χ p h)
    let V:=line (S:=Space d) (E:=Space d) (speed l e χ p h)
    law[fun x=>inner ℝ q (V x) | (inferInstance:MeasurableSpace (O d)).comap T] =ᵐ[law]
      law[fun x=>gain p*source (oldDen f) x q (e-l) | (inferInstance:MeasurableSpace (O d)).comap T] := by
  intro law l e χ T V
  have hB:Integrable (fun x=>gain p*source (oldDen f) x q (e-l)) law:=(src μ hm f hf hp₀ h4 q (e-l)).const_mul _
  apply VisitTerminalWeakUniqueness.strong law T T.continuous.measurable _ _ (((innerSL ℝ q).comp V).integrable_comp (first (moment μ hm))) hB
  intro φ hφ hc
  have h1:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  obtain ⟨K,hK⟩:=VisitTerminalProjectedContinuity.bounded φ h1 hc
  have hw:=(VisitTerminalWeakMarks.actual μ hm f hμ hf hp₀ h4 η i hη hh hh' hp hW q (fun _=>0)
    (integrable_zero _ _ _) φ h1 K hK).2.2
  exact hw.trans (VisitTerminalTestedScore.tested_cond law T T.continuous.measurable φ hφ.continuous.measurable _ hB
    (hB.bdd_mul (hφ.continuous.comp T.continuous).aestronglyMeasurable (ae_of_all _ (fun x=>(hK _).1))))
/-- The momentum score is at the same time the native score projection and the Gaussian
likelihood score projection. The latter has only Gaussian-mark O derivatives. -/
theorem momentum {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hm:HasMoment μ)
    (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hp₀:∀z,0<f z) (h4:fourth μ f≠⊤)
    (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128)
    {h p:ℝ} (hh:0≤h) (hh':h≤1/10) (hp:10≤p) (hW:h*(p+2)≤3/2) (q:Space d) :
    let law:=tapeLaw μ
    let l:=ldir η
    let e:=act η
    let r:=path l e ((rho η)⁻¹^2) p h
    let T:=read (S:=Space d) (E:=Space d) (ncol η i) r
    let mark:=fun x=>gain p*(source (oldDen f) x q l+(1+h)*source (oldDen f) x q (e-l))
    let normal:=fun x:Tape (Space d) (C m) (Space d)=>inner ℝ q (line r x)-r.2⁻¹*inner ℝ q x.2.2
    law[mark | (inferInstance:MeasurableSpace (O d)).comap T] =ᵐ[law]
      law[normal | (inferInstance:MeasurableSpace (O d)).comap T] := by
  intro law l e r T mark normal
  let d₀:=oldDen f
  let m₀:=VisitTerminalFreshDensity.ambient (ref m d)
  have hd:=regular f hf hp₀
  have hν:=VisitTerminalNativeLikelihood.actual μ f hμ hf hp₀
  let : IsProbabilityMeasure (densityLaw m₀ (den d₀)):=hν ▸ (inferInstance:IsProbabilityMeasure (tapeLaw μ))
  obtain ⟨_,_,_,_,_,_,hχ,hχ'⟩:=dirs η i hη
  have hv:=VisitTerminalJointFactor.usable hχ hχ' hh hh' hp hW
  have hσ:0<r.2:=mul_pos (VisitTerminalJointFactor.gain_pos (by linarith)) (Real.sqrt_pos.2 hv)
  let a:C m×ℝ:=(0,r.2⁻¹)
  let Y:=fun x:Tape (Space d) (C m) (Space d)=>inner ℝ q (line r x)
  have hi:Integrable Y law:=((innerSL ℝ q).comp (line r)).integrable_comp (first (moment μ hm))
  have hV:Integrable normal law:=hi.sub ((((innerSL ℝ q).comp extra).integrable_comp (first (moment μ hm))).const_mul _)
  have hZ:Integrable mark law:=((src μ hm f hf hp₀ h4 q l).add ((src μ hm f hf hp₀ h4 q (e-l)).const_mul (1+h))).const_mul _
  apply VisitTerminalWeakUniqueness.strong law T T.continuous.measurable mark normal hZ hV
  intro φ hφ hc
  have h1:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  obtain ⟨K,hK⟩:=VisitTerminalProjectedContinuity.bounded φ h1 hc
  have H:=(VisitTerminalWeakMarks.actual μ hm f hμ hf hp₀ h4 η i hη hh hh' hp hW q (fun _=>0)
    (integrable_zero _ _ _) φ h1 K hK).2.1
  have ht (G:Tape (Space d) (C m) (Space d)→ℝ)(hG:Integrable G law):=
    VisitTerminalTestedScore.tested_cond law T T.continuous.measurable φ hφ.continuous.measurable G hG
      (hG.bdd_mul (hφ.continuous.comp T.continuous).aestronglyMeasurable (ae_of_all _ (fun x=>(hK _).1)))
  have hr:T (dir a q)=(0,(0,q)):=by
    change (0,(line (ncol η i,(0:ℝ)) (dir a q),line r (dir a q)))=_
    simp [line_dir,ip2,a,inv_mul_cancel₀ hσ.ne']
  have hz(x:Tape (Space d) (C m) (Space d)):normal x=fderiv ℝ (Real.log ∘ den d₀) x (dir a q)+Y x:=by
    have c:=cancel d₀ (hd.1.differentiable (by norm_num)) hd.2 x a q
    simp [a,line_apply,real_inner_smul_right] at c
    dsimp [normal,Y];linarith
  have hb:=VisitTerminalBoundedIBP.tested m₀ (den d₀) (positive d₀ hd.2) (diff d₀ (hd.1.differentiable (by norm_num)))
    T (dir a q) φ h1 K hK Y normal (hν ▸ hV) (hν ▸ hi) hz
  rw [←hν,hr] at hb
  dsimp only at H
  change _=_-(∫x,φ (T x)*law[mark | (inferInstance:MeasurableSpace (O d)).comap T] x ∂law) at H
  rw [ht mark hZ] at H
  change _=_-(∫x,φ (T x)*law[normal | (inferInstance:MeasurableSpace (O d)).comap T] x ∂law) at hb
  rw [ht normal hV] at hb
  change (∫x,φ (T x)*mark x ∂law)=∫x,φ (T x)*normal x ∂law
  have hE:(∫x,φ (T x)*Y x ∂law)-(∫x,φ (T x)*mark x ∂law)=(∫x,φ (T x)*Y x ∂law)-(∫x,φ (T x)*normal x ∂law):=H.symm.trans hb
  linarith
end
end ColdStartV13.VisitTerminalStrongMom
#print axioms ColdStartV13.VisitTerminalStrongMom.velocity
#print axioms ColdStartV13.VisitTerminalStrongMom.momentum
namespace ColdStartV13.VisitTerminalImpulsePivot
open ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalFrozenSide ColdStartV13.VisitTerminalOriginalRead
noncomputable section
set_option maxHeartbeats 600000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- A rank-one coordinate pivot sends the selected old axis to the physical
impulse axis n and fixes every perpendicular row. -/
def turn (a n:H):H→L[ℝ]H:=ContinuousLinearMap.id ℝ H+(innerSL ℝ a).smulRight (n-a)
def undo (a n:H):H→L[ℝ]H:=ContinuousLinearMap.id ℝ H-(inner ℝ a n)⁻¹ • (innerSL ℝ a).smulRight (n-a)
theorem inverses (a n:H) (ha:inner ℝ a a=1) (h:inner ℝ a n≠0) (x:H):
    undo a n (turn a n x)=x ∧ turn a n (undo a n x)=x := by
  let v:=n-a
  let k:=inner ℝ a n
  have hv:inner ℝ a v=k-1:=by dsimp [v,k];rw [inner_sub_right,ha]
  constructor
  · change x+(inner ℝ a x) • v-k⁻¹ • ((inner ℝ a (x+inner ℝ a x • v)) • v)=x
    rw [inner_add_right,real_inner_smul_right,hv,smul_smul]
    have e:k⁻¹*(inner ℝ a x+inner ℝ a x*(k-1))=inner ℝ a x:=by field_simp [show k≠0 from h];ring
    rw [e];abel
  · change x-k⁻¹ • ((inner ℝ a x) • v)+(inner ℝ a (x-k⁻¹ • ((inner ℝ a x) • v))) • v=x
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,hv,smul_smul]
    have e:inner ℝ a x-k⁻¹*(inner ℝ a x*(k-1))=k⁻¹*inner ℝ a x:=by field_simp [show k≠0 from h];ring
    rw [e];abel
def chart (a n:H) (ha:inner ℝ a a=1) (h:inner ℝ a n≠0):H≃L[ℝ]H :=
  ContinuousLinearEquiv.equivOfInverse (turn a n) (undo a n)
    (fun x=>(inverses a n ha h x).1)
    (fun x=>(inverses a n ha h x).2)
theorem pivot_coeff {m:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128):
    inner ℝ (init i) (ncol η i)=(η i)^2-1 ∧ (127/128:ℝ)≤|inner ℝ (init i) (ncol η i)| := by
  have hA:inner ℝ (init i) (act η)=η i:=by
    rw [init,axread];change spareCompletion η i.castSucc=η i;exact Fin.snoc_castSucc _ _ _
  have hn:inner ℝ (init i) (ncol η i)=(η i)^2-1:=by
    have h0:inner ℝ (init i) (gs m)=0:=by rw [init,gs,axes];simp
    have h1:inner ℝ (init i) (init i)=1:=by rw [init,axes];simp
    rw [ncol,inner_sub_right,real_inner_smul_right,inner_add_right,hA,h0,h1];ring
  have hsq:(η i)^2≤1/128:= (Finset.single_le_sum (fun j (_:j∈(Finset.univ:Finset (Fin m)))=>sq_nonneg (η j)) (Finset.mem_univ i)).trans hη
  exact ⟨hn,by rw [hn,abs_of_nonpos (by linarith)];linarith⟩
def nativeChart {m:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128):C m≃L[ℝ]C m :=
  chart (init i) (ncol η i) (by rw [init,axes];simp) (fun h=>by have hb:=(pivot_coeff η i hη).2;rw [h,abs_zero] at hb;norm_num at hb)
theorem pivot_read {m:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128):
    nativeChart η i hη (init i)=ncol η i := by
  change init i+inner ℝ (init i) (init i) • (ncol η i-init i)=_
  rw [show inner ℝ (init i) (init i)=1 by rw [init,axes];simp,one_smul];abel
def bankChart {m d:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128):B m d≃L[ℝ]B m d :=
  (ContinuousLinearEquiv.refl ℝ (Space d)).prodCongr ((nativeChart η i hη).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ (Space d)))
theorem read {m d:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) (z:B m d):
    (bankChart η i hη z).1=z.1 ∧ (bankChart η i hη z).2 (init i)=z.2 (ncol η i) := by
  refine ⟨rfl,?_⟩
  change z.2 (nativeChart η i hη (init i))=_
  rw [pivot_read]
end
end ColdStartV13.VisitTerminalImpulsePivot
#print axioms ColdStartV13.VisitTerminalImpulsePivot.read
namespace ColdStartV13.VisitTerminalPivotLaw
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalFrozenSide ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalImpulsePivot ColdStartV13.RelativeDeBruijn ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.Reuse.Samplinglib.RadonNikodym
noncomputable section
set_option maxHeartbeats 650000
/-- The original positive full-state density after selecting N as the active momentum
row. Lebesgue scaling is independent of retained Y: the transformation is linear. -/
theorem actual {m d:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128)
    (μ:Measure (State d (m+1))) (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x):
    let T:=bankChart (d:=d) η i hη
    let Q:=(ref m d).map T
    let k:=oldDen f ∘ T.symm
    (μ.prod (stdGaussian (Space d))).map (T ∘ bc m d)=densityLaw Q k ∧
    Q.IsAddHaarMeasure ∧ ContDiff ℝ 2 k ∧ (∀x,0<k x) ∧ ∀x,
      (T (bc m d x)).1=x.1.1 ∧ (T (bc m d x)).2 (init i)=slot (ncol η i) x := by
  intro T Q k
  have hd:=regular f hf hp
  refine ⟨?_,T.isAddHaarMeasure_map _,hd.1.comp T.symm.contDiff,fun x=>hd.2 _,?_⟩
  · rw [←Measure.map_map T.continuous.measurable (bc m d).continuous.measurable,base_density μ f hμ hf hp]
    unfold densityLaw
    exact measurableEquiv_map_withDensity T.toHomeomorph.toMeasurableEquiv _ hd.1.continuous.measurable.ennreal_ofReal
  · intro x
    exact read η i hη (bc m d x)
/-- The spatial derivative at fixed N and remaining coordinates is the true pre-pivot
spatial derivative, including the direction of the manuscript's unaveraged score. -/
theorem spatial {m d:ℕ} (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) (f:B m d→ℝ) (hf:Differentiable ℝ f)
    (y:B m d) (q:Space d):
    let T:=bankChart (d:=d) η i hη
    fderiv ℝ (f ∘ T.symm) y (q,0)=fderiv ℝ f (T.symm y) (q,0) := by
  intro T
  have hp:T (q,0)=(q,0) :=by
    refine Prod.ext rfl ?_
    change ((nativeChart η i hη).symm.arrowCongr (ContinuousLinearEquiv.refl ℝ (Space d))) 0=0
    exact map_zero _
  have he:T.symm (q,0)=(q,0):=T.symm_apply_eq.2 hp.symm
  rw [fderiv_comp y (hf _) T.symm.differentiableAt,T.symm.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ f _) he
end
end ColdStartV13.VisitTerminalPivotLaw
#print axioms ColdStartV13.VisitTerminalPivotLaw.actual
#print axioms ColdStartV13.VisitTerminalPivotLaw.spatial
namespace ColdStartV13.VisitTerminalSideVariation
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped ProbabilityTheory MeasureTheory
noncomputable section
set_option maxHeartbeats 800000
variable {A Θ T E:Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A] [mΘ:MeasurableSpace Θ] [mT:MeasurableSpace T]
 [NormedAddCommGroup E] [InnerProductSpace ℝ E] [mE:MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
omit [Nonempty A] [StandardBorelSpace A] in
/-- Joint all-parameter measurability, including marks depending on the observed
coordinate, varying conditional prior, and varying physical precision. -/
theorem measurable_param (κ:Kernel Θ A) [IsMarkovKernel κ] (g:T→Θ) (hg:Measurable g)
    (R:A→E×E) (hR:Measurable R) (b χ p h:T→ℝ) (o:T→E) (hb:Measurable b) (hχ:Measurable χ)
    (hp:Measurable p) (hh:Measurable h) (ho:Measurable o) (J:T×A→ℝ) (hJ:Measurable J):
    Measurable (fun t:T=>post (κ (g t)) R (b t) (χ t) (p t) (h t) (o t) (fun a=>J (t,a))) := by
  let k:=κ.comap g hg
  let w₀:=fun z:T×A=>w (b z.1) (χ z.1) (p z.1) (h z.1) (R z.2) (o z.1)
  have hw:Measurable w₀:=by unfold w₀ w var VisitTerminalRowLikelihood.residual;fun_prop
  have H (F:T×A→ℝ)(hf:Measurable F):
      Measurable (fun t:T=>num (κ (g t)) R (b t) (χ t) (p t) (h t) (o t) (fun a=>F (t,a))) :=
    (hw.mul hf).stronglyMeasurable.integral_kernel_prod_right' (κ:=k) |>.measurable
  exact (H J hJ).div (H _ measurable_const)
/-- The fresh noise may enter the raw derivative mark through O, so the usual
CE statement for a function of the old array alone does not suffice. -/
theorem native (P:Measure Θ) [IsProbabilityMeasure P] (κ:Kernel Θ A) [IsMarkovKernel κ]
    (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h) (F:E×A→ℝ) (mF:Measurable F):
    let K:=κ ×ₖ Kernel.const Θ (stdGaussian E)
    let law:=P ⊗ₘ K
    let O:=fun z:Θ×(A×E)=>center b h (R z.2.1)+Real.sqrt (var b χ p h) • z.2.2
    let T:=fun z:Θ×(A×E)=>(z.1,O z)
    let Z:=fun z:Θ×(A×E)=>F (O z,z.2.1)
    Integrable Z law → law[Z | (inferInstance:MeasurableSpace (Θ×E)).comap T]=ᵐ[law]
      fun z=>post (κ z.1) R b χ p h (O z) (fun a=>F (O z,a)) := by
  intro K law O T Z HI
  let B:=fun q:Θ×E=>post (κ q.1) R b χ p h q.2 (fun a=>F (q.2,a))
  have hb:Measurable B:=measurable_param κ Prod.fst measurable_fst R hR _ _ _ _ _ measurable_const measurable_const
    measurable_const measurable_const measurable_snd _ (mF.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hmO:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  apply VisitTerminalSideBayes.assemble P K Z HI O hmO B hb
  filter_upwards [((Measure.integrable_compProd_iff HI.aestronglyMeasurable).1 HI).1] with θ hi
  have hk:K θ=(κ θ).prod (stdGaussian E):=by dsimp only [K];rw [Kernel.prod_apply,Kernel.const_apply]
  rw [hk] at hi ⊢
  exact VisitTerminalFullMarkedKernel.actual_post (κ θ) R hR hv F mF hi
/-- Real source tape and real noisy-array row, conditioning jointly on old side
and output (no reset, independent replacement, or fabricated conditional prior). -/
theorem original (μ:Measure A) [IsProbabilityMeasure μ] (S:A→Θ) (hS:Measurable S) (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (F:E×A→ℝ) (mF:Measurable F) :
    let raw:=μ.prod (stdGaussian E)
    let κ:=condDistrib id S μ
    let O:=fun z:A×E=>center b h (R z.1)+Real.sqrt (var b χ p h) • z.2
    let Q:=fun z:A×E=>(S z.1,O z)
    let Z₀:=fun z:A×E=>F (O z,z.1)
    Integrable Z₀ raw → raw[Z₀ | (inferInstance:MeasurableSpace (Θ×E)).comap Q]=ᵐ[raw]
      fun z=>post (κ (S z.1)) R b χ p h (O z) (fun a=>F (O z,a)) := by
  intro raw κ O Q Z₀ HI
  let : IsMarkovKernel κ:=inferInstanceAs (IsMarkovKernel (condDistrib id S μ))
  let k:=κ ×ₖ Kernel.const Θ (stdGaussian E)
  let ν:=(μ.map S) ⊗ₘ k
  let f:=fun z:A×E=>(S z.1,z)
  let T:=fun z:Θ×(A×E)=>(z.1,O z.2)
  let Z:=fun z:Θ×(A×E)=>F (O z.2,z.2.1)
  let : IsProbabilityMeasure (μ.map S):=(Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure ((μ.map S) ⊗ₘ k))
  have H:=VisitTerminalTrueSidePosterior.split μ S hS (stdGaussian E)
  have mo:Measurable O:=by dsimp [O,VisitTerminalMarkedBayes.center];fun_prop
  have mz:Measurable Z:=mF.comp ((mo.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hzi:Integrable Z ν:=(H.integrable_comp mz.aestronglyMeasurable).1 HI
  have mt:Measurable T:=measurable_fst.prodMk (mo.comp measurable_snd)
  have he:=native (μ.map S) κ R hR hv F mF hzi
  exact (VisitTerminalTrueSidePosterior.back raw ν f H T mt Z mz hzi).trans (H.quasiMeasurePreserving.ae_eq_comp he)
end
end ColdStartV13.VisitTerminalSideVariation
#print axioms ColdStartV13.VisitTerminalSideVariation.original
namespace ColdStartV13.VisitTerminalConditionedEndpoint
open MeasureTheory ProbabilityTheory Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalPaddedFrame
open ColdStartV13.VisitTerminalOriginalMarks ColdStartV13.VisitTerminalFrozenSide ColdStartV13.VisitTerminalRowMarkMoments
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalPairedRow
open ColdStartV13.VisitComplementDensity ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonMomentStep
open scoped ENNReal
noncomputable section
variable {A Θ:Type*} [MeasurableSpace A] [Nonempty A] [StandardBorelSpace A] [MeasurableSpace Θ]
set_option maxHeartbeats 800000
theorem fibres_four {V:Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (μ:Measure A) [IsProbabilityMeasure μ] (S:A→Θ) (hS:Measurable S) (F:A→V) (mF:Measurable F) (hF:MemLp F 4 μ) :
    ∀ᵐθ∂μ.map S,MemLp F 4 (condDistrib id S μ θ) := by
  have H:Integrable (fun z=>‖F z‖^4) μ:=by
    simpa only [show (4:ℝ≥0∞).toReal=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using (hF.integrable_norm_rpow (by norm_num) (by norm_num))
  exact (fibres μ S hS _ (mF.norm.pow_const 4) H).mono (fun θ h=>four mF.aestronglyMeasurable h)
/-- Physical same-side scalar endpoint C_(1/p)-C_0 on the full, unattenuated density
with literal l and e−l impulse marks. Each fibre pays its own fourth, so only the
unconditioned fourth of the raw score is an input, not a uniform conditional one. -/
theorem original {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hM:HasMoment μ)
    (f:State d (m+1)→ℝ) (hf:ContDiff ℝ 2 f) (hp₀:∀z,0<f z) (h4:fourth μ f≠⊤)
    (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128) {p:ℝ} (hp:10≤p) (q:Space d)
    (J:Space d→ℝ) {K:NNReal} (hJ:LipschitzWith K J):
    let A:=VisitTerminalFrozenSide.Z m d
    let ν:=μ.prod (stdGaussian (Space d))
    let S:=side (d:=d) (ncol η i)
    let e:=act η
    let l:=ldir η
    let R:=pair (d:=d) e l
    let U:=fun z:A=>pos f q J z.1
    let Z:=fun z:A=>raw f l q z.1
    let F:=fun z:A=>raw f (e-l) q z.1
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    ∀ᵐ θ ∂ν.map S,let κ:=condDistrib id S ν θ
      let D:=fun t o=>dens κ R b χ p t o*VisitTerminalPairVariation.price κ R b χ p t o U Z F
      Integrable (Function.uncurry D) ((volume.restrict (Ioc 0 (1/p))).prod (volume:Measure (Space d))) ∧
      VisitTerminalPairedFTC.C κ R b χ p (1/p) U Z F-VisitTerminalPairedFTC.C κ R b χ p 0 U Z F=
        ∫t in (0:ℝ)..(1/p),∫o,D t o := by
  intro A ν S e l R U Z F b χ
  have hν:HasMoment ν:=prod_hasMoment hM (std_hasMoment (E:=Space d))
  have hR:MemLp R 4 ν:=(idFour hν).continuousLinearMap_comp R
  have HU:MemLp U 4 ν:=(posFour μ hM f hf hp₀ h4 q J hJ).comp_fst _
  have HZ:MemLp Z 4 ν:=(rawFour μ hM f hf hp₀ h4 l q).comp_fst _
  have HF:MemLp F 4 ν:=(rawFour μ hM f hf hp₀ h4 (e-l) q).comp_fst _
  have hD:Continuous (absScore f):=(hf.log (fun x=>(hp₀ x).ne')).continuous_fderiv (by norm_num)
  have hcJ:=hJ.continuous
  have hpos:Continuous U:=by dsimp [U,A,VisitTerminalOriginalMarks.pos];fun_prop
  have hr (k:C m):Continuous (fun z:VisitTerminalFrozenSide.Z m d=>raw f k q z.1):=by dsimp [raw];fun_prop
  obtain ⟨_,_,_,_,_,_,hχ,hχ₁⟩:=dirs η i hη
  have hb:0<b:=VisitTerminalJointFactor.gain_pos (by linarith)
  filter_upwards [fibres_four ν S S.continuous.measurable R R.continuous.measurable hR,
    fibres_four ν S S.continuous.measurable U hpos.measurable HU,
    fibres_four ν S S.continuous.measurable Z (hr l).measurable HZ,
    fibres_four ν S S.continuous.measurable F (hr (e-l)).measurable HF] with θ r u z ff
  exact VisitTerminalIntegratedOriginal.actual (condDistrib id S ν θ) R R.continuous.measurable r hp hb hχ hχ₁
    U Z F hpos.measurable (hr l).measurable (hr (e-l)).measurable u z ff
end
end ColdStartV13.VisitTerminalConditionedEndpoint
#print axioms ColdStartV13.VisitTerminalConditionedEndpoint.original
namespace ColdStartV13.VisitTerminalKernelContinuity
open Set Filter MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalMarkedBayes
open scoped Topology
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def sp (b χ p h:ℝ) (z:E×E) (o:E):= (var b χ p h)⁻¹ • VisitTerminalRowLikelihood.residual b h z o
def vel (b χ p h:ℝ) (z:E×E) (o:E):=b • z.2+
  (dvar b χ h/(2*var b χ p h)) • (o-VisitTerminalMarkedBayes.center b h z)
def gammaQ (b χ p h:ℝ) (z:E×E) (o:E):=score b χ p h z o-(Module.finrank ℝ E:ℝ)*dvar b χ h/(2*var b χ p h)
omit [FiniteDimensional ℝ E] in
theorem balance (z:E×E) (o:E) {b χ p h:ℝ} (hv:0<var b χ p h):
    gammaQ b χ p h z o+(Module.finrank ℝ E:ℝ)*(dvar b χ h/(2*var b χ p h))+
       inner ℝ (sp b χ p h z o) (vel b χ p h z o)=0 := by
  let R:=VisitTerminalRowLikelihood.residual b h z o
  have hr:o-VisitTerminalMarkedBayes.center b h z=(-R):=by dsimp [R,VisitTerminalRowLikelihood.residual,VisitTerminalMarkedBayes.center];abel
  unfold gammaQ score sp vel
  rw [hr]
  simp only [R,real_inner_smul_left,inner_add_right,real_inner_smul_right,inner_neg_right,real_inner_self_eq_norm_sq]
  field_simp [hv.ne'];ring
omit [FiniteDimensional ℝ E] in
theorem vel_read (z:E×E) (G:E) {b χ p h:ℝ} (hv:0<var b χ p h):
    vel b χ p h z (VisitTerminalMarkedBayes.center b h z+Real.sqrt (var b χ p h) • G)=
      b • z.2+(dvar b χ h/(2*Real.sqrt (var b χ p h))) • G := by
  unfold vel
  rw [add_sub_cancel_left,smul_smul]
  congr 2
  field_simp [hv.ne',(Real.sqrt_pos.2 hv).ne']
  nlinarith only [congrArg (fun x:ℝ=>dvar b χ h*x) (Real.sq_sqrt hv.le)]
omit [FiniteDimensional ℝ E] in
theorem O_weight (z:E×E) (o e:E) {b χ p h:ℝ} (hv:0<var b χ p h) (t:ℝ) :
    HasDerivAt (fun u:ℝ=>w b χ p h z (o+u • e))
      (w b χ p h z (o+t • e)*inner ℝ (sp b χ p h z (o+t • e)) e) t := by
  have hd:HasDerivAt (fun u:ℝ=>VisitTerminalRowLikelihood.residual b h z (o+u • e)) (-e) t := by
    simpa only [VisitTerminalRowLikelihood.residual,VisitTerminalMarkedBayes.center,id_eq,one_smul] using
      ((((hasDerivAt_id t).smul_const e).const_add o).const_sub (VisitTerminalMarkedBayes.center b h z))
  have hx:=((hd.norm_sq.neg.div_const (2*var b χ p h)).exp)
  apply hx.congr_deriv
  dsimp only [sp,w,Pi.neg_apply]
  rw [real_inner_smul_left,inner_neg_right]
  field_simp [hv.ne']
/-- Gaussian gradient multiplied by its unnormalized density is uniformly bounded in
both the observed coordinate and the latent center (no inverse marginal involved). -/
theorem global_gradient (r:ℝ) {v:ℝ} (_hr:0≤r) (hv:0<v) :
    r*Real.exp (-r^2/(2*v))≤1+2*v := by
  let t:=r^2/(2*v)
  have ht:0≤t:=by dsimp [t];positivity
  have hv':2*v*t=r^2:=by dsimp [t];field_simp [hv.ne']
  have hrt:r≤(1+2*v)*(1+t):=by nlinarith [sq_nonneg (r-1)]
  calc
    _ =r*Real.exp (-t):=congrArg (fun x=>r*Real.exp x) (by dsimp [t];ring)
    _ =r*(Real.exp t)⁻¹:=congrArg (r*·) (Real.exp_neg t)
    _ =r/Real.exp t:=(div_eq_mul_inv r (Real.exp t)).symm
    _ ≤1+2*v:= (div_le_iff₀ (Real.exp_pos _)).2 (hrt.trans (mul_le_mul_of_nonneg_left ((add_comm 1 t).le.trans (Real.add_one_le_exp t)) (by positivity)))
omit [FiniteDimensional ℝ E] in
theorem O_bound (z:E×E) (o e:E) {b χ p h:ℝ} (hv:0<var b χ p h):
    |w b χ p h z o*inner ℝ (sp b χ p h z o) e|≤((1+2*var b χ p h)/(var b χ p h))*‖e‖ := by
  let v:=var b χ p h
  let r:=VisitTerminalRowLikelihood.residual b h z o
  have hw:0<w b χ p h z o:=pos _ _ _ _ _ _
  have hb:=global_gradient ‖r‖ (norm_nonneg r) hv
  rw [abs_mul,abs_of_pos hw,sp,real_inner_smul_left,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le)]
  calc
    _ ≤w b χ p h z o*(v⁻¹*(‖r‖*‖e‖)):=by gcongr;exact abs_real_inner_le_norm _ _
    _ =(‖r‖*w b χ p h z o)*(‖e‖/v):=by ring
    _ ≤(1+2*v)*(‖e‖/v):=mul_le_mul_of_nonneg_right hb (by positivity)
    _ =_:=by ring
end
end ColdStartV13.VisitTerminalKernelContinuity
#print axioms ColdStartV13.VisitTerminalKernelContinuity.balance
namespace ColdStartV13.VisitTerminalOutputCovariance
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open ColdStartV13.VisitTerminalRowLikelihood ColdStartV13.VisitTerminalKernelContinuity
noncomputable section
set_option maxHeartbeats 650000
variable {A E:Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ E] in
/-- Directional derivative in the *observed momentum*, without a moment condition
on X. The weighted Gaussian spatial derivative is bounded uniformly on all fibers. -/
theorem num_O (μ:Measure A) (R:A→E×E) (hR:Measurable R) {b χ p h:ℝ} (hv:0<var b χ p h)
    (Z:A→ℝ) (mZ:Measurable Z) (iZ:Integrable Z μ) (o e:E) (t:ℝ) :
    let T:=fun u:ℝ=>o+u • e
    let H:=fun u a=>inner ℝ (sp b χ p h (R a) (T u)) e
    HasDerivAt (fun s=>num μ R b χ p h (T s) Z)
      (num μ R b χ p h (T t) (fun a=>Z a*H t a)) t := by
  intro T H
  let K:=(1+2*var b χ p h)/(var b χ p h)*‖e‖
  let W:=fun u a=>w b χ p h (R a) (T u)
  let F:=fun u a=>W u a*Z a
  let D:=fun u a=>(W u a*H u a)*Z a
  have mw(u:ℝ):Measurable (W u):=by dsimp [W,w,VisitTerminalRowLikelihood.residual];fun_prop
  have mh(u:ℝ):Measurable (H u):=by dsimp [H,sp,VisitTerminalRowLikelihood.residual];fun_prop
  have hi:Integrable (F t) μ:= iZ.norm.mono' ((mw t).mul mZ).aestronglyMeasurable (ae_of_all _ (fun a=>by
    change ‖w b χ p h (R a) (T t)*Z a‖≤‖Z a‖
    rw [norm_mul,Real.norm_of_nonneg (pos _ _ _ _ _ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (le_one hv _ _)))
  have hd(s:ℝ)(a:A):HasDerivAt (fun u=>F u a) (D s a) s:=(O_weight (R a) o e hv s).mul_const _
  have he(s:ℝ)(a:A):‖D s a‖≤K*‖Z a‖:=by
    rw [show D s a=(W s a*H s a)*Z a from rfl,norm_mul]
    exact mul_le_mul_of_nonneg_right (O_bound (R a) (T s) e hv) (norm_nonneg _)
  have H':=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=F) (F':=D)
    (s:=Set.univ) (x₀:=t) Filter.univ_mem (.of_forall (fun u=>((mw u).mul mZ).aestronglyMeasurable)) hi
    (((mw t).mul (mh t)).mul mZ).aestronglyMeasurable
    (ae_of_all _ (fun a s _=>he s a)) (iZ.norm.const_mul K) (ae_of_all _ (fun a s _=>hd s a))).2
  apply H'.congr_deriv
  exact integral_congr_ae (ae_of_all _ (fun a=>by change (W t a*H t a)*Z a = W t a*(Z a*H t a);ring))
omit [FiniteDimensional ℝ E] in
/-- Exact derivative of a posterior source in O is *its actual posterior covariance*,
valid for every output, including singular fixed-side priors and unbounded L¹ marks. -/
theorem posterior (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (Z:A→ℝ) (mZ:Measurable Z) (iZ:Integrable Z μ) (o e:E) (t:ℝ):
    let T:=fun u:ℝ=>o+u • e
    let P:=post μ R b χ p h (T t)
    let S:=fun a=>inner ℝ (sp b χ p h (R a) (T t)) e
    HasDerivAt (fun u=>post μ R b χ p h (T u) Z)
      (P (fun a=>Z a*S a)-P Z*P S) t := by
  intro T P S
  have h1:=num_O μ R hR hv Z mZ iZ o e t
  have h0:=num_O μ R hR hv (fun _=>1) measurable_const (integrable_const _) o e t
  dsimp only at h1 h0
  simp only [one_mul] at h0
  have hD: num μ R b χ p h (T t) (fun _=>1)≠0:=(denom R hR hv (T t)).ne'
  apply (h1.div h0 hD).congr_deriv
  dsimp only [P,post,S,T] at hD ⊢
  field_simp [hD]
omit [FiniteDimensional ℝ E] in
/-- Apply the preceding theorem to every component of a true affine-in-output
mark, in particular the native raw score O+(X−O)/v or transported h-velocity. -/
theorem affine (μ:Measure A) [IsProbabilityMeasure μ] (R:A→E×E) (hR:Measurable R)
    {b χ p h:ℝ} (hv:0<var b χ p h) (Z:A→ℝ) (mZ:Measurable Z) (iZ:Integrable Z μ)
    (o e k:E) (t c:ℝ):
    let T:=fun u:ℝ=>o+u • e
    let P:=post μ R b χ p h (T t)
    let S:=fun a=>inner ℝ (sp b χ p h (R a) (T t)) e
    HasDerivAt (fun u=>c*inner ℝ k (T u)+post μ R b χ p h (T u) Z)
      (c*inner ℝ k e+(P (fun a=>Z a*S a)-P Z*P S)) t := by
  intro T P S
  have ht:HasDerivAt T e t:=by simpa only [T,id_eq,one_smul] using (((hasDerivAt_id t).smul_const e).const_add o)
  exact (((innerSL ℝ k).hasFDerivAt.comp_hasDerivAt t ht).const_mul c).add (posterior μ R hR hv Z mZ iZ o e t)
end
end ColdStartV13.VisitTerminalOutputCovariance
#print axioms ColdStartV13.VisitTerminalOutputCovariance.posterior
#print axioms ColdStartV13.VisitTerminalOutputCovariance.affine
namespace ColdStartV13.VisitTerminalTwoMomentumAdjoints
open MeasureTheory Set
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitNativeDensityIBP
noncomputable section
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
def d (f:E→ℝ) (j:E) (x:E):=fderiv ℝ f x j
def delta (p f:E→ℝ) (j:E) (x:E):= -d (Real.log ∘ p) j x*f x-d f j x
def paid (μ:Measure E) (p φ f:E→ℝ) (e:E):Prop:=
  Integrable (fun x=>d (Real.log ∘ p) e x*(φ x*f x)) μ ∧ Integrable (fun x=>φ x*f x) μ ∧
    Integrable (fun x=>d φ e x*f x) μ ∧ Integrable (fun x=>φ x*d f e x) μ
theorem pay_adjoint (m:Measure E) [m.IsAddHaarMeasure] (p φ f:E→ℝ) (j:E)
    (hp:Differentiable ℝ p) (hpos:∀o,0<p o) (hφ:Differentiable ℝ φ) (hf:Differentiable ℝ f)
    (hi:paid (densityLaw m p) p φ f j):
    let μ:=densityLaw m p
    Integrable (fun x=>φ x*delta p f j x) μ ∧
       (∫x,φ x*delta p f j x ∂μ)=∫x,d φ j x*f x ∂μ := by
  intro μ
  obtain ⟨s,pr,dφ,df⟩:=hi
  refine ⟨(s.neg.sub df).congr (ae_of_all _ (fun x=>?_)),?_⟩
  · change -(d (Real.log ∘ p) j x*(φ x*f x))-φ x*d f j x=φ x*delta p f j x
    unfold delta;ring
  · exact density_coordinate_ibp m p φ f j hpos hp hφ hf s pr dφ df
/-- Both mixed adjoints are transferred in o at fixed (Y,N). A single retained
position derivative of p is enough, never a square-integrable retained Hessian.
Here H=P(U_i V_j) is the true marked flux (not the product of the two means);
A=D_i V_j, s_i=D_i log p. For momentum w_i=o_i+s_i, the correction is u·V. -/
theorem physical (m:Measure E) [m.IsAddHaarMeasure] (p u s H A V:E→ℝ) (i j:E)
    (hp:Differentiable ℝ p) (hpos:∀o,0<p o) (hu:Differentiable ℝ u) (hs:Differentiable ℝ s)
    (hH:Differentiable ℝ H) (hA:Differentiable ℝ A):
    let w:=fun o:E=>inner ℝ i o+s o
    let μ:=densityLaw m p
    paid μ p w H j→paid μ p u A j→Integrable (fun x=>u x*d s j x*V x) μ →
      (∫x,w x*delta p H j x+u x*delta p A j x-u x*d s j x*V x ∂μ)=
      ∫x,(inner ℝ i j)*u x*V x+d w j x*(H x-u x*V x)+d u j x*A x ∂μ := by
  intro w μ hwH huA hC
  have hw:Differentiable ℝ w:=(innerSL ℝ i).differentiable.add hs
  have h₁:=pay_adjoint m p w H j hp hpos hw hH hwH
  have h₂:=pay_adjoint m p u A j hp hpos hu hA huA
  have hD(x:E):d w j x=inner ℝ i j+d s j x:=by
    change fderiv ℝ (fun o:E=>(innerSL ℝ i) o+s o) x j=_
    rw [fderiv_fun_add (innerSL ℝ i).differentiableAt (hs _),(innerSL ℝ i).fderiv];rfl
  let L₁:=fun x=>w x*delta p H j x
  let L₂:=fun x=>u x*delta p A j x
  let R₁:=fun x=>d w j x*H x
  let R₂:=fun x=>d u j x*A x
  let C:=fun x=>u x*d s j x*V x
  calc
    _ = (∫x,L₁ x+L₂ x ∂μ)-(∫x,C x ∂μ):=integral_sub (h₁.1.add h₂.1) hC
    _ = ((∫x,L₁ x ∂μ)+(∫x,L₂ x ∂μ))-(∫x,C x ∂μ):=congrArg (·-(∫x,C x ∂μ)) (integral_add h₁.1 h₂.1)
    _ = ((∫x,R₁ x ∂μ)+(∫x,R₂ x ∂μ))-(∫x,C x ∂μ):=congrArg (·-(∫x,C x ∂μ)) (congrArg₂ (·+·) h₁.2 h₂.2)
    _ = (∫x,R₁ x+R₂ x ∂μ)-(∫x,C x ∂μ):=congrArg (·-(∫x,C x ∂μ)) (integral_add hwH.2.2.1 huA.2.2.1).symm
    _ = (∫x,R₁ x+R₂ x-C x ∂μ):=(integral_sub (hwH.2.2.1.add huA.2.2.1) hC).symm
    _ = _:=integral_congr_ae (ae_of_all _ (fun x=>by dsimp only [R₁,R₂,C];rw [hD];ring))
end
end ColdStartV13.VisitTerminalTwoMomentumAdjoints
#print axioms ColdStartV13.VisitTerminalTwoMomentumAdjoints.physical
namespace ColdStartV13.VisitTerminalAbsoluteStrip
open MeasureTheory Real Set Filter
open ColdStartV13.VisitTerminalCappedBracket
noncomputable section
open ColdStartV13.VisitTerminalEndpointFubini (strip)
/-- Native integrated endpoint variant: a signed FTC on the physical interval suffices; no uniform output envelope or C¹ in precision. -/
theorem integrated (ρ : Measure ℝ) [IsFiniteMeasure ρ] (hρ : ∀ᵐ p ∂ρ,10≤p)
    (C D : ℝ→ℝ→ℝ) (hD : Measurable (Function.uncurry D)) (hC : Measurable (fun p=>C (1/p) p-C 0 p))
    (B : ℝ) (_hB : 0≤B)
    (hD₁ : ∀ᵐ p ∂ρ,C (1/p) p-C 0 p=∫h in (0:ℝ)..(1/p),D h p)
    (hprice : ∀h∈Ioc (0:ℝ) (1/10),Integrable (fun p=>strip D (h,p)) ρ ∧
      (∫ p,strip D (h,p) ∂ρ)≤B) :
    Integrable (fun p=>C (1/p) p-C 0 p) ρ ∧
    (∫p,|C (1/p) p-C 0 p| ∂ρ)≤B/10 := by
  let σ := (volume : Measure ℝ).restrict (Ioc 0 (1/10))
  let f := strip D
  have hm : Measurable f := by
    change Measurable (fun z:ℝ×ℝ=>if z.2≤1/z.1 then |D z.1 z.2| else 0)
    exact (continuous_abs.measurable.comp hD).piecewise (measurableSet_le measurable_snd (measurable_const.div measurable_fst)) measurable_const
  have nn (z : ℝ×ℝ) : 0≤f z := by dsimp [f,strip,cut]; split <;> positivity
  have hs : ∀ᵐ h ∂σ, h∈Ioc (0:ℝ) (1/10) := ae_restrict_mem measurableSet_Ioc
  have hν : IsFiniteMeasure σ := by dsimp [σ]; infer_instance
  have hP : Integrable f (σ.prod ρ) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · exact hs.mono fun h hh=>(hprice h hh).1
    · have hme : StronglyMeasurable (fun h=>∫p,‖f (h,p)‖ ∂ρ) := hm.stronglyMeasurable.norm.integral_prod_right'
      apply (integrable_const B).mono' hme.aestronglyMeasurable
      filter_upwards [hs] with h hh
      have hEq (p : ℝ) : ‖f (h,p)‖=f (h,p) := Real.norm_of_nonneg (nn _)
      simp only [hEq,Real.norm_of_nonneg (integral_nonneg (fun p=>nn (h,p)))]
      exact (hprice h hh).2
  have hpoint : ∀ᵐ p ∂ρ, |C (1/p) p-C 0 p|≤∫ h,f (h,p) ∂σ := by
    filter_upwards [hρ,hD₁,hP.prod_left_ae] with p hp hc hi
    have hp₀ : 0<p := by linarith
    have hin : 1/p≤1/10 := (div_le_div_iff₀ hp₀ (by norm_num : (0:ℝ)<10)).2 (by linarith)
    have h0 : 0≤1/p := by positivity
    have hsub : Ioc (0:ℝ) (1/p)⊆Ioc 0 (1/10) := Ioc_subset_Ioc_right hin
    have hf₀ : IntegrableOn (fun h=>f (h,p)) (Ioc 0 (1/10)) volume := hi
    have heq : EqOn (fun h=>f (h,p)) (fun h=>|D h p|) (Ioc 0 (1/p)) := by
      intro h hh
      have hc0 : p≤1/h := (le_div_iff₀ hh.1).2 (by linarith only [(le_div_iff₀ hp₀).1 hh.2])
      change (if p≤1/h then |D h p| else 0)=_
      split <;> simp_all
    rw [hc,intervalIntegral.integral_of_le h0]
    apply abs_integral_le_integral_abs.trans
    rw [←setIntegral_congr_fun measurableSet_Ioc heq]
    exact setIntegral_mono_set hf₀ (ae_of_all _ (fun h=>nn (h,p))) (Filter.Eventually.of_forall hsub)
  have hS := hP.integral_prod_right
  have hI := hS.mono' hC.aestronglyMeasurable hpoint
  refine ⟨hI,(integral_mono_ae hI.abs hS hpoint).trans ?_⟩
  rw [←integral_prod_symm _ hP,integral_prod _ hP]
  have hle : (∫h,∫p,f (h,p) ∂ρ ∂σ) ≤ ∫ _ : ℝ,B ∂σ :=
    integral_mono_ae hP.integral_prod_left (integrable_const _) (hs.mono fun h hh=>(hprice h hh).2)
  apply hle.trans_eq
  change (∫_ in Ioc (0:ℝ) (1/10), B)=_
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by norm_num)]
  simp; ring
end
end ColdStartV13.VisitTerminalAbsoluteStrip
#print axioms ColdStartV13.VisitTerminalAbsoluteStrip.integrated
