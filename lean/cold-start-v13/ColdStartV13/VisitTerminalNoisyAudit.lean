import ColdStartV13.PolynomialMoment
import ColdStartV13.VisitTerminalOriginalRead
import ColdStartV13.VisitTerminalFreshDensity
import ColdStartV13.VisitPostChartFourthTransport
import ColdStartV13.VisitTerminalSharpAll
import ColdStartV13.VisitPostChartNative
namespace ColdStartV13.VisitTerminalNativePacking
open WithLp
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalSpatialMotion
noncomputable section
def unpack {m d:ℕ} (y:Tape (Space d) (C m) (Space d)) : Raw m d :=
  (((y.1,toLp 2 (fun ij:Fin (m+1)×Fin d=>y.2.1 (ax (some ij.1)) ij.2)),y.2.1 (ax none)),y.2.2)
theorem left {m d:ℕ} (x:Raw m d) : unpack (pack m d x)=x := by
  refine Prod.ext (Prod.ext (Prod.ext rfl ?_) ?_) rfl
  · ext j
    change bank m d x (ax (some j.1)) j.2=x.1.1.2 j
    rw [read_col]; rfl
  · exact read_col none x
theorem right {m d:ℕ} (y:Tape (Space d) (C m) (Space d)) : pack m d (unpack y)=y := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  apply ContinuousLinearMap.ext; intro v
  have he : v=∑i:Option (Fin (m+1)),v i • ax i := by
    simpa only [ax,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using ((EuclideanSpace.basisFun (Option (Fin (m+1))) ℝ).sum_repr v).symm
  change bank m d (unpack y) v=y.2.1 v
  conv_lhs => rw [he,map_sum]
  conv_rhs => rw [he,map_sum]
  apply Finset.sum_congr rfl; intro i _
  simp only [map_smul,read_col]
  cases i with
  | none => rfl
  | some i => ext j; rfl
def chart (m d:ℕ) : Raw m d≃L[ℝ]Tape (Space d) (C m) (Space d) :=
  (LinearEquiv.ofBijective (pack m d).toLinearMap
    ⟨Function.LeftInverse.injective (left (m:=m) (d:=d)),Function.RightInverse.surjective (right (m:=m) (d:=d))⟩).toContinuousLinearEquiv
theorem chart_eq (m d:ℕ) (x:Raw m d) : chart m d x=pack m d x := rfl
end
end ColdStartV13.VisitTerminalNativePacking
#print axioms ColdStartV13.VisitTerminalNativePacking.chart_eq
namespace ColdStartV13.VisitTerminalNativeLikelihood
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalNativePacking ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
noncomputable section
abbrev B (m d:ℕ) := Base (Space d) (C m) (Space d)
abbrev R (m d:ℕ) := State d (m+1)×Space d
def baseL (m d:ℕ) : R m d→L[ℝ]B m d := (old (S:=Space d) (C:=C m) (E:=Space d)).comp
  ((pack m d).comp ((ContinuousLinearMap.id ℝ _).prod (0:R m d→L[ℝ]Space d)))
def bx {m d:ℕ} (b:B m d) : R m d := (unpack (b.1,(b.2,0))).1
theorem bl {m d:ℕ} (r:R m d) : bx (baseL m d r)=r := by
  exact congrArg Prod.fst (left (r,(0:Space d)))
theorem br {m d:ℕ} (b:B m d) : baseL m d (bx b)=b := by
  exact congrArg (fun x:Tape (Space d) (C m) (Space d)=>(x.1,x.2.1)) (right (b.1,(b.2,(0:Space d))))
def bc (m d:ℕ) : R m d≃L[ℝ]B m d := (LinearEquiv.ofBijective (baseL m d).toLinearMap
    ⟨Function.LeftInverse.injective (bl (m:=m) (d:=d)),Function.RightInverse.surjective (br (m:=m) (d:=d))⟩).toContinuousLinearEquiv
theorem same {m d:ℕ} (x:Raw m d) : bc m d x.1=old ((pack m d) x) := by
  apply Function.LeftInverse.injective (br (m:=m) (d:=d))
  exact (bl x.1).trans (congrArg Prod.fst (left x)).symm
def ref (m d:ℕ) : Measure (B m d) := ((vol d (m+1)).prod (volume:Measure (Space d))).map (bc m d)
instance (m d:ℕ) : (ref m d).IsAddHaarMeasure := by
  let : (vol d (m+1)).IsAddHaarMeasure := by unfold vol;infer_instance
  let : SFinite (vol d (m+1)) := by unfold vol;infer_instance
  exact (bc m d).isAddHaarMeasure_map _
def oldDen {m d:ℕ} (f:State d (m+1)→ℝ) (y:B m d) := pairDensity f ((bc m d).symm y)
theorem regular {m d:ℕ} (f:State d (m+1)→ℝ) (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) :
  ContDiff ℝ 2 (oldDen f) ∧ ∀y,0<oldDen f y :=
  ⟨(((hf.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)) : ContDiff ℝ 2 (fun x:R m d=>f x.1*stdDensity x.2)).comp (bc m d).symm.contDiff,
   fun _=>mul_pos (hp _) (stdDensity_pos _)⟩
theorem base_density {m d:ℕ} (μ:Measure (State d (m+1))) (f:State d (m+1)→ℝ)
    (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) :
    (μ.prod (stdGaussian (Space d))).map (bc m d)=densityLaw (ref m d) (oldDen f) := by
  let T:=bc m d
  let Q:= (vol d (m+1)).prod (volume:Measure (Space d))
  have hr : μ.prod (stdGaussian (Space d))=densityLaw Q (pairDensity f) := by
    rw [hμ,stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity hf.continuous.measurable.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    apply withDensity_congr_ae
    exact ae_of_all _ (fun z=>(ENNReal.ofReal_mul (hp z.1).le).symm)
  have hT:=T.continuous.measurable
  have hd:Measurable (oldDen f) := (regular f hf hp).1.continuous.measurable
  rw [hr]
  ext s hs
  unfold densityLaw
  rw [Measure.map_apply hT hs,withDensity_apply _ (hT hs),withDensity_apply _ hs]
  change _=∫⁻x in s,ENNReal.ofReal (oldDen f x) ∂Q.map T
  rw [setLIntegral_map hs hd.ennreal_ofReal hT]
  apply setLIntegral_congr_fun (hT hs)
  intro x _
  change ENNReal.ofReal (pairDensity f x)=ENNReal.ofReal (pairDensity f (T.symm (T x)))
  rw [T.symm_apply_apply]
/-- The post-chart actual raw tape, with Gaussian G0 and G adjoined, agrees with the
density in the native conditional score and continuity-equation lemmas. -/
theorem actual {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (f:State d (m+1)→ℝ)
    (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) :
    let γ:=stdGaussian (Space d)
    ((μ.prod γ).prod γ).map (pack m d) =
      densityLaw (VisitTerminalFreshDensity.ambient (ref m d)) (den (oldDen f)) := by
  intro γ
  let T:=bc m d
  let J:=VisitTerminalFreshDensity.join (S:=Space d) (C:=C m) (E:=Space d)
  have h1:=base_density μ f hμ hf hp
  have h2:=VisitTerminalFreshDensity.independent (ref m d) (oldDen f)
    ((regular f hf hp).1.differentiable (by norm_num)) (regular f hf hp).2
  have hcomp : (fun x:Raw m d=>J (T x.1,x.2))=pack m d := by
    funext x
    change ((T x.1).1,((T x.1).2,x.2))=pack m d x
    rw [show T x.1=old (pack m d x) from same x];rfl
  rw [← h2,← h1]
  change _=(((μ.prod γ).map T).prod γ).map J
  have hprod:=Measure.map_prod_map (μ.prod γ) γ T.continuous.measurable (measurable_id:Measurable (id:Space d→Space d))
  rw [Measure.map_id] at hprod
  rw [hprod,
    Measure.map_map J.continuous.measurable (T.continuous.measurable.prodMap measurable_id)]
  exact congrArg (fun j:Raw m d→Tape (Space d) (C m) (Space d)=>((μ.prod γ).prod γ).map j) hcomp.symm
end
end ColdStartV13.VisitTerminalNativeLikelihood
#print axioms ColdStartV13.VisitTerminalNativeLikelihood.actual
namespace ColdStartV13.VisitTerminalNativeMarks
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.ComparisonMomentStep ColdStartV13.PolynomialMoment
noncomputable section
set_option maxHeartbeats 700000
theorem score_int {m d:ℕ} (μ:Measure (State d m)) [IsProbabilityMeasure μ]
    (f:State d m→ℝ) (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (u:State d m) :
    Integrable (fun x=>absScore f x u) μ := by
  have hD : Continuous (absScore f) := (hf.log (fun x=>(hp x).ne')).continuous_fderiv (by norm_num)
  have h4I := (lintegral_ofReal_ne_top_iff_integrable (hD.norm.pow 4).aestronglyMeasurable (ae_of_all μ (fun x=>(pow_nonneg (norm_nonneg (absScore f x)) 4)))).1 h4
  have hu:= (ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hD
  apply (((integrable_const (μ:=μ) (1:ℝ)).add h4I).mul_const ‖u‖).mono' hu.aestronglyMeasurable
  exact ae_of_all _ (fun x=>(absScore f x).le_opNorm u |>.trans (mul_le_mul_of_nonneg_right
    (by change ‖absScore f x‖≤1+‖absScore f x‖^4; by_cases H: ‖absScore f x‖≤1
        · linarith [show 0≤‖absScore f x‖^4 by positivity]
        · have h:=pow_le_pow_right₀ (le_of_not_ge H) (show 1≤4 by norm_num); simpa using (le_trans h (show ‖absScore f x‖^4≤1+‖absScore f x‖^4 by linarith)))
    (norm_nonneg _)))
theorem split {m d:ℕ} (f:State d (m+1)→ℝ) (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x)
    (x:R m d) (a:B m d) :
    fderiv ℝ (Real.log ∘ oldDen f) (bc m d x) a =
      absScore f x.1 (((bc m d).symm a).1) - inner ℝ x.2 (((bc m d).symm a).2) := by
  let T:=bc m d
  let D:=ContinuousLinearMap.fst ℝ (State d (m+1)) (Space d)
  let G:=ContinuousLinearMap.snd ℝ (State d (m+1)) (Space d)
  let L:=fun z:R m d=>Real.log (f z.1)
  let N:=fun z:R m d=>Real.log (stdDensity z.2)
  have hr:Real.log ∘ oldDen f=(L+N) ∘ T.symm := by
    funext y;exact Real.log_mul (hp _).ne' (stdDensity_pos _).ne'
  have hL : HasFDerivAt L ((absScore f x.1).comp D) x :=
    ((hf.log (fun y=>(hp y).ne')).differentiable (by norm_num) x.1).hasFDerivAt.comp x D.hasFDerivAt
  have hN : HasFDerivAt N ((fderiv ℝ (Real.log ∘ stdDensity) x.2).comp G) x :=
    ((stdDensity_contDiff.log (fun y=>(stdDensity_pos y).ne')).differentiable (by norm_num) x.2).hasFDerivAt.comp x G.hasFDerivAt
  have hLN: HasFDerivAt (L+N) _ (T.symm (T x)) := (T.symm_apply_apply x).symm ▸ hL.add hN
  rw [hr,(hLN.comp (T x) T.symm.hasFDerivAt).fderiv]
  rw [T.symm_apply_apply]
  change absScore f x.1 _ + fderiv ℝ (fun z:Space d=>Real.log (stdDensity z)) x.2 _=_
  rw [log_normal,sub_eq_add_neg]; rfl
def tapeLaw {m d:ℕ} (μ:Measure (State d (m+1))) :=
  (((μ.prod (stdGaussian (Space d))).prod (stdGaussian (Space d))).map (pack m d))
instance {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] : IsProbabilityMeasure (tapeLaw μ) :=
  (Measure.isProbabilityMeasure_map_iff (pack m d).continuous.measurable.aemeasurable).2 inferInstance
theorem moment {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hM:HasMoment μ) : HasMoment (tapeLaw μ) :=
  map_lipschitz (pack m d).lipschitzWith (prod_hasMoment (prod_hasMoment hM (std_hasMoment (E:=Space d))) (std_hasMoment (E:=Space d)))
theorem first {A:Type*} [NormedAddCommGroup A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A] {μ:Measure A} (h:HasMoment μ) :
    Integrable (fun x:A=>x) μ :=
  integrable_of_growth h measurable_id.stronglyMeasurable.aestronglyMeasurable (C:=1) 1 (ae_of_all _ (fun x=>by simp))
theorem mark {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (f:State d (m+1)→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (u:B m d) :
    Integrable (fun x:Tape (Space d) (C m) (Space d)=>fderiv ℝ (Real.log ∘ oldDen f) (old x) u) (tapeLaw μ) := by
  let P:=bc m d
  let γ:=stdGaussian (Space d)
  have hplus:=score_int μ f hf hp h4 (P.symm u).1
  have hminus : Integrable (fun z:Space d=>inner ℝ z (P.symm u).2) γ := by
    have hi:Integrable (fun z:Space d=>inner ℝ (P.symm u).2 z) γ := (innerSL ℝ (P.symm u).2).integrable_comp (first (std_hasMoment (E:=Space d)))
    exact hi.congr (ae_of_all _ (fun z=>real_inner_comm _ _))
  have hD:=((regular f hf hp).1.log (fun y=>((regular f hf hp).2 y).ne')).continuous_fderiv (by norm_num)
  have hc:Continuous (fun x:Tape (Space d) (C m) (Space d)=>fderiv ℝ (Real.log ∘ oldDen f) (old x) u) :=
    ((ContinuousLinearMap.apply ℝ ℝ u).continuous.comp hD).comp old.continuous
  apply (integrable_map_measure hc.aestronglyMeasurable (pack m d).continuous.measurable.aemeasurable).2
  have H:=((hplus.comp_fst γ).sub (hminus.comp_snd μ)).comp_fst γ
  apply H.congr (ae_of_all _ (fun x=>?_))
  change _=fderiv ℝ (Real.log ∘ oldDen f) (old (pack m d x)) u
  rw [←same];exact (split f hf hp x.1 u).symm
theorem src {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hM:HasMoment μ) (f:State d (m+1)→ℝ)
    (hf:ContDiff ℝ 2 f) (hp:∀x,0<f x) (h4:fourth μ f≠⊤) (q:Space d) (r:C m) :
    Integrable (fun x=>source (oldDen f) x q r) (tapeLaw μ) := by
  have H:=mark μ f hf hp h4 (0,(innerSL ℝ r).smulRight q)
  let E:=((innerSL ℝ q).comp (line (S:=Space d) (E:=Space d) (r,(0:ℝ))))
  have hi:=E.integrable_comp (first (moment μ hM))
  apply H.add hi |>.congr (ae_of_all _ fun x=>?_)
  change _+inner ℝ q (x.2.1 r+(0:ℝ) • x.2.2)=_
  simp only [zero_smul,add_zero]; rfl
end
end ColdStartV13.VisitTerminalNativeMarks
#print axioms ColdStartV13.VisitTerminalNativeMarks.src
namespace ColdStartV13.VisitTerminalWeakMarks
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalOriginalRead
open ColdStartV13.VisitTerminalNativeLikelihood ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitComplementDensity ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.ExponentialSquareMoment
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalRankLift
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 960000
theorem pos {m d:ℕ} (p:B m d→ℝ) (hp:Differentiable ℝ p) (hpos:∀x,0<p x)
    (x:Tape (Space d) (C m) (Space d)) (q:Space d) :
    fderiv ℝ (Real.log ∘ den p) x (q,0)=fderiv ℝ (Real.log ∘ p) (old x) (q,0) := by
  let f:=Real.log ∘ p
  let g:=fun z:Space d=>Real.log (stdDensity z)
  have he: Real.log ∘ den p=(f ∘ old)+(g ∘ extra) := funext (fun z=>Real.log_mul (hpos _).ne' (stdDensity_pos _).ne')
  have h1:HasFDerivAt (f ∘ old) ((fderiv ℝ f (old x)).comp old) x :=
    ((hp.log (fun z=>(hpos z).ne')) (old x)).hasFDerivAt.comp x (old (S:=Space d) (C:=C m) (E:=Space d)).hasFDerivAt
  have h2:HasFDerivAt (g ∘ extra) ((fderiv ℝ g (extra x)).comp extra) x :=
    ((stdDensity_contDiff.log (fun z=>(stdDensity_pos z).ne')).differentiable (by norm_num) (extra x)).hasFDerivAt.comp x (extra (S:=Space d) (C:=C m) (E:=Space d)).hasFDerivAt
  rw [he,(h1.add h2).fderiv]
  change _+fderiv ℝ g (extra x) 0 = _
  rw [map_zero,add_zero];rfl
theorem actual {m d:ℕ} (μ:Measure (State d (m+1))) [IsProbabilityMeasure μ] (hM:HasMoment μ)
    (f:State d (m+1)→ℝ) (hμ:μ=densityLaw (vol d (m+1)) f) (hf:ContDiff ℝ 2 f) (hpos:∀x,0<f x)
    (h4:fourth μ f≠⊤)
    (η:Fin m→ℝ) (i:Fin m) (hη:∑j,(η j)^2≤1/128)
    {h p:ℝ} (hh:0≤h) (hh':h≤1/10) (hp:10≤p) (hW:h*(p+2)≤3/2)
    (q:Space d) (J:Space d→ℝ) (hJ:Integrable (fun x:Tape (Space d) (C m) (Space d)=>J x.1) (tapeLaw μ))
    (φ:Space d×(Space d×Space d)→ℝ) (hφ:ContDiff ℝ 1 φ) (K:ℝ) (hK:∀x,‖φ x‖≤K ∧ ‖fderiv ℝ φ x‖≤K) :
    let law:=tapeLaw μ
    let d₀:=oldDen f
    let χ:=(rho η)⁻¹^2
    let l:=ldir η
    let e:=act η
    let r:=path l e χ p h
    let v:=speed l e χ p h
    let T:=read (S:=Space d) (E:=Space d) (ncol η i) r
    let u:=fun x=>fderiv ℝ (Real.log ∘ d₀) (old x) (q,0)+J x.1
    let z:=fun x=>source d₀ x q l
    let a:=fun x=>source d₀ x q (e-l)
    (∫x,fderiv ℝ φ (T x) (q,0) ∂law)=(∫x,φ (T x)*J x.1 ∂law)-(∫x,φ (T x)*law[u | (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T] x ∂law) ∧
    (∫x,fderiv ℝ φ (T x) (0,(0,q)) ∂law)=(∫x,φ (T x)*inner ℝ q (line r x) ∂law)-
      (∫x,φ (T x)*law[fun y=>gain p*(z y+(1+h)*a y) | (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T] x ∂law) ∧
    (∫x,φ (T x)*inner ℝ q (line v x) ∂law)=(∫x,φ (T x)*law[fun y=>gain p*a y | (inferInstance:MeasurableSpace (Space d×(Space d×Space d))).comap T] x ∂law) := by
  intro law d₀ χ l e r v T u z a
  let refv:=VisitTerminalFreshDensity.ambient (ref m d)
  have heq : law=densityLaw refv (den d₀) := VisitTerminalNativeLikelihood.actual μ f hμ hf hpos
  let : IsProbabilityMeasure (densityLaw refv (den d₀)) := heq ▸ (inferInstance:IsProbabilityMeasure (tapeLaw μ))
  have hReg:=regular f hf hpos
  have hdiff:=hReg.1.differentiable (by norm_num)
  have hu:Integrable u law := (mark μ f hf hpos h4 (q,0)).add hJ
  have hZ:Integrable z law := src μ hM f hf hpos h4 q l
  have hF:Integrable a law := src μ hM f hf hpos h4 q (e-l)
  have hX:Integrable (fun x=>x) law:=first (moment μ hM)
  obtain ⟨he,hl,hle,hn,hen,hnn,hχ,hχ₁⟩:=dirs η i hη
  rw [heq] at hX hZ hF hu ⊢
  have hB:Integrable (fun x:Tape (Space d) (C m) (Space d)=>J x.1) (densityLaw refv (den d₀)) := heq ▸ hJ
  refine ⟨?_,VisitTerminalPhysicalWeak.actual refv d₀ hdiff hReg.2 l e (ncol η i) hl he hle hn hen hnn hχ hχ₁ hh hh' hp hW q φ hφ K hK hX hZ hF⟩
  have hu0:T (q,0)=(q,0) := by
    change (q,((0:C m→L[ℝ]Space d) (ncol η i)+(0:ℝ) • (0:Space d),(0:C m→L[ℝ]Space d) r.1+r.2 • (0:Space d)))=(q,((0:Space d),0))
    simp
  have hPo := VisitTerminalBoundedIBP.tested refv (den d₀) (positive d₀ hReg.2) (diff d₀ hdiff) T (q,0)
    φ hφ K hK _ u hu hB (fun x=>by rw [pos d₀ hdiff hReg.2])
  rw [hu0] at hPo; exact hPo
end
end ColdStartV13.VisitTerminalWeakMarks
#print axioms ColdStartV13.VisitTerminalWeakMarks.actual
namespace ColdStartV13.VisitTerminalNoisyCertificate
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitStackPriceCalculus
open scoped NNReal ENNReal
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitTerminalSharpShear
open ColdStartV13.VisitTerminalNativeMarks ColdStartV13.VisitTerminalNativeLikelihood
open ColdStartV13.VisitTerminalWeakMarks ColdStartV13.VisitTerminalInputProbability
open ColdStartV13.VisitTerminalPaddedFrame ColdStartV13.VisitTerminalGaussianScore
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalReadGeometry
noncomputable section
set_option maxHeartbeats 1150000
/-- The physical source properties needed by the bounded C¹ score and velocity tests
are discharged on the actual complete tree and true regenerated Gaussian comparison law.
No separate terminal density, score moment, or post-chart integrability is an input. -/
theorem source {d A K s:ℕ} [Nontrivial (Space d)] {κ:ℝ} (hA:90≤A) (hK:16≤K) (hdy:K=2^s) (hCut:A^2≤K)
    {U:Space d→ℝ} (hk:1≤κ) (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U)
    (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀:Space d) (hmode:∀x,U x₀≤U x) (depth:ℕ) (hd:depth≤K) :
    let p:=s*A
    let F:=posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let m:=physicalCount p depth+size p depth
    let n:=M p depth
    let last:=Fin.last m
    ∃ C:State d n≃State d n, ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀ g₁ g₂ x,let z := draw g₁ g₂ (VisitTerminalFullArrayPack.pack p depth d x)
        (C x).1=rootReadout F g₁ g₂ 1 z ∧ (C x).1=x.1+(1/2:ℝ) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x))=
          actualLocalReadout F g₁ g₂ w.val zeroGain z) ∧
      ∀ {ξ:ℝ} (_:0<ξ) (hist:ℕ→ℝ×ℝ) (j t:ℕ) (g₁ g₂:ℝ) (ζ:Fin (paddedRows p (depth+1) (size p depth) g₁ g₂).length→ℝ)
          (_:∀i,0≤ζ i) (_:∀i,ζ i≤1),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (size p depth) g₁ g₂)
        let μ:=reindex hh (inputLaw F depth ξ hist j (depth+1) (size p depth) t g₁ g₂ (paths p depth) ζ)
        let ν:=μ.map C
        IsProbabilityMeasure ν ∧ HasMoment ν ∧ ∃f:State d n→ℝ,ν=densityLaw (vol d n) f ∧ ContDiff ℝ 2 f ∧
          (∀x,0<f x) ∧ fourth ν f≠⊤ ∧
          tapeLaw ν=densityLaw (VisitTerminalFreshDensity.ambient (ref m d)) (den (oldDen f)) := by
  intro p F m n last
  obtain ⟨C,hC,hI,hL,hH,hfix,_,hread,hM⟩:=VisitTerminalSharpPhysical.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode depth hd
  refine ⟨C,hC,hI,hfix,hread,?_⟩
  intro ξ hξ hist j t g₁ g₂ ζ hζ hζ' hh μ ν
  let P:=inputLaw F depth ξ hist j (depth+1) (size p depth) t g₁ g₂ (paths p depth) ζ
  let : IsProbabilityMeasure P:=VisitTerminalInputProbability.actual F depth ξ hist j (depth+1) (size p depth) t g₁ g₂ (paths p depth) ζ
  let : IsProbabilityMeasure μ:=VisitTerminalInputProbability.idx hh P inferInstance
  let : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff hC.continuous.measurable.aemeasurable).2 inferInstance
  have hraw:=VisitPostChartTaggedFourth.native F depth hξ hist j (depth+1) (size p depth) t (scheduled_row_inputs hA hK hdy hCut).1 g₁ g₂ (paths p depth) (paths_inj p depth) ζ hζ hζ'
  have hH0:0≤((n:ℝ)+1)*(cap A K hK:ℝ) := mul_nonneg (by positivity) (cap A K hK).coe_nonneg
  obtain ⟨f,hf,hReg,hPos,hfour⟩:=VisitPostChartNative.reindexed hh P hraw C hC hI
    (by positivity:0≤1+9*((n:ℝ)+1)) hH0 (fun x=>hL (C x)) hH
  have hQ:=lt_of_le_of_lt hfour (by unfold price; finiteness)
  exact ⟨inferInstance,(hM hξ hist j t g₁ g₂ ζ hζ hζ').1,f,hf,hReg,hPos,hQ.ne,VisitTerminalNativeLikelihood.actual ν f hf hReg hPos⟩
end
end ColdStartV13.VisitTerminalNoisyCertificate
#print axioms ColdStartV13.VisitTerminalNoisyCertificate.source
