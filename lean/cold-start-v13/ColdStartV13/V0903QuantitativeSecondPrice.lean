import ColdStartV13.V0903ClockRemainderActualE
import ColdStartV13.VisitStackAuxiliaryBPActualUFCE
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark

/-! The shear-fibre LSI cost at the original finite-p observation. Its
two terms are the actual Eβ body test and Uβ; the potentially large zβ
is absent because n is orthogonal to the retained momentum direction.
The upper/diagonal entropy bounds are not assumptions of this lemma. -/
namespace ColdStartV13.V0903QuantitativeSecondPrice
open MeasureTheory ProbabilityTheory Real ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (atom peek)
open VisitTerminalActualUpperLaw (Block pack unpack equiv)
open VisitTerminalCalibratedDirect (hi)
open VisitTerminalPaddedFrame (act ldir ncol dirs rho rho_price)
open VisitSparePhysical (precisionGain spareGain observedColumn)
open VisitSubarrayCoordinates (spareCompletion)
open VisitStackAuxiliaryBPObservedMarks (U F0)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitJointPhaseWhite (Joint)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw raw_jets)
open VisitTerminalProjectedLaw (cost)
open V0903QuantitativeArray (E)
open V0903ClockOriginalTransverse (bodyRow)
open V0903ClockTransverseRows (transverse coefficient)
open RelativeDeBruijn (densityLaw)
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped RealInnerProductSpace Gradient ENNReal MeasureTheory
noncomputable section
set_option maxHeartbeats 1600000
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "A" => ArraySpace (m+1) d
local notation "B" => Block d m
local notation "γ" => stdGaussian X

theorem F0_is_read (g:B→ℝ)(η:Fin m→ℝ)(r:ℝ)(x:B)(q:X):
    inner ℝ (F0 g η r x) q=transverse g η η r q x:=by
  rw [VisitStackAuxiliaryBPObservedMarks.trans_test]
  unfold transverse V0903ClockTransverseRows.coord V0903ClockTransverseRows.body
  rw [VisitTerminalUpperPhysicalMarks.contract]
  unfold VisitTerminalUpperPhysicalMarks.residual VisitTerminalUpperPhysicalMarks.z coefficient
  simp only [←sq]
  ring

private theorem half_sq_price {a b t q : ℝ} (e:t^2≤(a+(1/2:ℝ)*b)^2) (h:a^2≤q) :
    (1/2:ℝ)*t^2≤b^2+q:=by
  nlinarith only [e,h,sq_nonneg (a-(1/2:ℝ)*b),sq_nonneg b]

/-- The η-contraction identity also proves F0 is square-integrable when
the measured *same* Eβ is; there is no second assumed Fisher budget. -/
theorem bundle (μ:Measure S)[IsProbabilityMeasure μ](hm:ExponentialSquareMoment.HasMoment μ)
    (f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀y,0<f y)(lf:μ=densityLaw (vol d (m+1)) f)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J:X→ℝ)(dJ:ContDiff ℝ 2 J){Lj:NNReal}(lj:LipschitzWith Lj (gradient J))
    (η:Fin m→ℝ)(j:Fin m)(mass:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (C:S≃S)(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (sp:∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (tr:∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w):
    let n:=ncol η j
    let a:=spareCompletion η
    let b:=observedColumn a (Fin.last m) (precisionGain p)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (m+1)) g
    let T:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last m)) η p
    let V:=fun y:S=>momentum f n y-(1/2:ℝ) • position f J y
    let U':=fun y:S=>U (g ∘ unpack) J (pack y)
    let E':=E g J k p b C
    (μ.prod γ).map T=ν.map pack →
    (ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) T (V ∘ Prod.fst))≤
      ∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν) ∧
    (ENNReal.ofReal (cost (μ.prod γ) T (position f J ∘ Prod.fst))≤
      ∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν) ∧
    (ENNReal.ofReal (cost (μ.prod γ) T (position f J ∘ Prod.fst)+
      cost (μ.prod γ) T (momentum f (act η-ldir η) ∘ Prod.fst))≤
      ∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν) ∧
    ((∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν)≠⊤ →
      MemLp (U (g ∘ unpack) J) 2 ((μ.prod γ).map T) ∧
      (μ.prod γ)[position f J ∘ Prod.fst|MeasurableSpace.comap T inferInstance]=ᵐ[μ.prod γ]
        U (g ∘ unpack) J ∘ T):=by
  intro n a b g ν T V U' E' law
  let P:=μ.prod γ
  let em:S≃ᵐB:=(equiv d m).toHomeomorph.toMeasurableEquiv
  let W(r:Fin m→ℝ):A→L[ℝ]X:=(lift (Fin.snoc r 0)).adjoint
  let R:=rho η*spareGain a (Fin.last m) (precisionGain p)
  let payoff:=fun y:S=>ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2)
  have mT:Measurable T:=(VisitTerminalCalibratedDirect.measurable_hi (fun y:S=>y.1) measurable_fst
    (fun y i=>peek i.castSucc y) (Measurable.of_eval (fun (i:Fin m)=>(peek i.castSucc).measurable))
    (peek (Fin.last m)) (peek (Fin.last m)).measurable η).comp (measurable_const.prodMk measurable_id)
  let : IsProbabilityMeasure ν:=by
    have h:IsProbabilityMeasure (ν.map em):=law ▸ (Measure.isProbabilityMeasure_map_iff (μ:=μ.prod γ) (f:=T) mT.aemeasurable).2 (inferInstance:IsProbabilityMeasure (μ.prod γ))
    exact (Measure.isProbabilityMeasure_map_iff em.measurable.aemeasurable).1 h
  have rg:=raw_jets k hk pk b
  let : (vol d (m+1)).IsAddHaarMeasure:=by unfold vol;infer_instance
  have cg:=VisitFullArrayChart.positive_C2_density_of_chart (vol d (m+1)) C cc ic _ rg.1 rg.2
  have cu:=VisitStackAuxiliaryBPObservedMarks.U_continuous (g ∘ unpack)
    (cg.2.1.comp (equiv d m).symm.contDiff) (fun y=>cg.2.2 _) J dJ
  have mu:Measurable U':=cu.measurable.comp em.measurable
  have mE:Measurable E':=by
    have ma:Continuous (V0903QuantitativeResidual.array : (X×A→L[ℝ]ℝ)→A):=by
      unfold V0903QuantitativeResidual.array;fun_prop
    have mz:=VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C ic.continuous k hk pk
    exact (ma.measurable.comp (measurable_fderiv ℝ _)).sub ((lift _).continuous.comp mz).measurable
  by_cases I:(∫⁻y,payoff y ∂ν)=⊤
  · change (_≤∫⁻y,payoff y ∂ν) ∧ (_≤∫⁻y,payoff y ∂ν) ∧ (_≤∫⁻y,payoff y ∂ν) ∧ ((∫⁻y,payoff y ∂ν)≠⊤ → _)
    rw [I];exact ⟨le_top,le_top,le_top,fun hn=>False.elim (hn rfl)⟩
  have lp {Y:Type}[NormedAddCommGroup Y][MeasurableSpace Y][BorelSpace Y][SecondCountableTopology Y]
      (D:S→Y)(mD:Measurable D)(leD:∀y,ENNReal.ofReal (‖D y‖^2)≤payoff y):MemLp D 2 ν:=
    (memLp_two_iff_integrable_sq_norm mD.aestronglyMeasurable).2
      ⟨(mD.norm.pow_const 2).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun _=>sq_nonneg _))).2
        ((lintegral_mono leD).trans_lt (lt_top_iff_ne_top.mpr I))⟩
  have lu:MemLp U' 2 ν:=lp U' mu (fun y=>ENNReal.ofReal_le_ofReal
    (show ‖U' y‖^2≤‖U' y‖^2+‖E' y‖^2 from le_add_of_nonneg_right (sq_nonneg _)))
  have le:MemLp E' 2 ν:=lp E' mE (fun y=>ENNReal.ofReal_le_ofReal
    (show ‖E' y‖^2≤‖U' y‖^2+‖E' y‖^2 from le_add_of_nonneg_left (sq_nonneg _)))
  have mp:MeasurePreserving (em.symm ∘ T) P ν:=by
    refine ⟨em.symm.measurable.comp mT,?_⟩
    rw [←Measure.map_map em.symm.measurable mT,law]
    exact em.map_symm_map
  have lr:R≠0:=by
    have hr:0<rho η:=(rho_price η mass).1
    have eq:(rho η)^2=1-∑i,(η i)^2:=by simp only [rho,spareCompletion,Fin.snoc_last];rw [sq_sqrt (by linarith)]
    apply (mul_pos hr (div_pos (sqrt_pos.mpr ?_) hr)).ne'
    change 0 < (precisionGain p)^2-(1-(rho η)^2)
    rw [eq];linarith only [(precisionGain_bounds hp).2.1,mass]
  have fv(x:B):F0 (g ∘ unpack) η R x=W η (E' (unpack x)):=by
    apply ext_inner_right ℝ
    intro q
    rw [F0_is_read,show inner ℝ (W η (E' (unpack x))) q=inner ℝ (E' (unpack x)) (lift (Fin.snoc η 0) q)
      from (lift (Fin.snoc η 0)).adjoint_inner_left _ _]
    exact (V0903QuantitativeBody.actual C cc ic sp tr J (dJ.differentiable (by norm_num)) η η hp k hk pk x q lr).symm
  have pos:=VisitStackAuxiliaryBPActualUFCE.actual μ ν hm f g df pf h4 cg.2.1 cg.2.2 lf rfl η mass hp J dJ lj
  have iun:MemLp (U (g ∘ unpack) J ∘ T) 2 P:=by
    simpa only [U',Function.comp_def,show ∀x:B,pack (em.symm x)=x from em.apply_symm_apply] using lu.comp_measurePreserving mp
  have ifv:MemLp (F0 (g ∘ unpack) η R ∘ T) 2 P:=by
    have h:(F0 (g ∘ unpack) η R ∘ T)=(fun z=>W η (E' (em.symm (T z)))):=funext (fun z=>fv (T z))
    rw [h]
    exact ((W η).comp_memLp' le).comp_measurePreserving mp
  have pce: P[position f J ∘ Prod.fst|(MeasurableSpace.comap T inferInstance)]=ᵐ[P] (U (g ∘ unpack) J ∘ T):=(pos law iun ifv).1
  have aold:=VisitTerminalOriginalPhaseVectors.actual μ hm f df pf h4 J lj
  have iln:MemLp (momentum f n) 2 μ:=((aold.1 n).2).mono_exponent (by norm_num)
  have ilu:MemLp (position f J) 2 μ:=aold.2.2.2.2.mono_exponent (by norm_num)
  have A0:=dirs η j mass
  have orth:inner ℝ n (act η)=0:=(real_inner_comm _ _).trans A0.2.2.2.2.1
  have ni:Integrable (fun x:B=>W (bodyRow n) (E' (unpack x))) (ν.map pack):=by
    apply (integrable_map_equiv em _).2
    change Integrable (fun y=>W (bodyRow n) (E' (em.symm (em y)))) ν
    simp only [MeasurableEquiv.symm_apply_apply]
    exact ((W (bodyRow n)).comp_memLp' le).integrable (by norm_num : 1≤(2:ℝ≥0∞))
  have hId:MemLp (id:B→B) 2 (ν.map pack):=by
    rw [←law]
    have l4:MemLp T 4 (μ.prod γ):=VisitStackAuxiliaryBPActualUpperMoments.actual μ hm η p
    have l2:MemLp T 2 (μ.prod γ):=l4.mono_exponent (by norm_num)
    exact (memLp_map_measure_iff (g:=(id:B→B)) (f:=T) (μ:=μ.prod γ) continuous_id.aestronglyMeasurable mT.aemeasurable).2 l2
  have nce:P[momentum f n ∘ Prod.fst|(MeasurableSpace.comap T inferInstance)]=ᵐ[P] (fun x:B=>W (bodyRow n) (E' (unpack x))) ∘ T:=by
    have vv:=V0903ClockRemainderActualE.actual μ f df pf lf J (dJ.differentiable (by norm_num)) η mass
      hp k hk pk C cc ic sp tr n
    have Z:(fun y:S=>momentum f n y-inner ℝ n (act η) • momentum f (ldir η) y)=momentum f n:=by
      funext y
      rw [orth,zero_smul,sub_zero]
    have iz:Integrable (fun y:S=>momentum f n y-inner ℝ n (act η) • momentum f (ldir η) y) μ:=by
      rw [Z]
      exact iln.integrable (by norm_num : 1≤(2:ℝ≥0∞))
    have he:=vv law iz ni hId
    rw [←Z]
    exact he
  let M:=fun y:S=>W (bodyRow n) (E' y)-(1/2:ℝ) • U' y
  have iV:MemLp (V ∘ Prod.fst) 2 P:=(iln.sub (ilu.const_smul (1/2:ℝ))).comp_fst γ
  have wce:P[V ∘ Prod.fst|(MeasurableSpace.comap T inferInstance)]=ᵐ[P] M ∘ em.symm ∘ T:=by
    have fa:Integrable (momentum f n ∘ Prod.fst) P:=(iln.integrable (by norm_num : 1≤(2:ℝ≥0∞))).comp_fst γ
    have fb:Integrable ((1/2:ℝ) • (position f J ∘ Prod.fst)) P:=
      Integrable.smul (1/2:ℝ) ((ilu.integrable (by norm_num : 1≤(2:ℝ≥0∞))).comp_fst γ)
    have c1:=condExp_sub (μ:=P) fa fb (MeasurableSpace.comap T inferInstance)
    have c2:=condExp_smul (μ:=P) (1/2:ℝ) (position f J ∘ Prod.fst) (MeasurableSpace.comap T inferInstance)
    filter_upwards [c1,c2,pce,nce] with z a1 a2 a3 a4
    change P[((momentum f n ∘ Prod.fst)-(1/2:ℝ) • (position f J ∘ Prod.fst))|(MeasurableSpace.comap T inferInstance)] z=_
    rw [a1,Pi.sub_apply,a2,Pi.smul_apply,a3,a4]
    change W (bodyRow n) (E' (em.symm (T z))) -(1/2:ℝ) • U (g ∘ unpack) J (T z)=
      W (bodyRow n) (E' (em.symm (T z))) -(1/2:ℝ) • U (g ∘ unpack) J (pack (em.symm (T z)))
    rw [show pack (em.symm (T z))=T z from em.apply_symm_apply _]
  have cW (r:VisitTerminalPaddedFrame.C m)(hr:inner ℝ r r=1)(x:A):‖W (bodyRow r) x‖^2≤‖x‖^2:=by
    let L:=VisitTerminalComplementLift.lift (J:=Fin d) r
    have op:‖L‖≤1:=by
      apply L.opNorm_le_bound zero_le_one
      intro u
      rw [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      rw [←real_inner_self_eq_norm_sq,VisitTerminalComplementLift.lift_inner,hr,one_mul,real_inner_self_eq_norm_sq]
    change ‖(lift (Fin.snoc (fun i:Fin m=>r (some i.castSucc)) 0)).adjoint x‖^2≤‖x‖^2
    rw [←V0903ClockBodyTensor.native_read r x]
    apply le_trans _ (V0903ClockBodyTensor.bounded x)
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (L.adjoint.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (by simpa only [LinearIsometryEquiv.norm_map] using op))
  have ⟨h₁,h₂⟩:(0:ℝ)≤1/2 ∧ (1/2:ℝ)≤1:=by norm_num
  have bound(y:S):1/2*‖M y‖^2≤‖U' y‖^2+‖E' y‖^2:=by
    have h:=norm_sub_le (W (bodyRow n) (E' y)) ((1/2:ℝ) • U' y)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h₁] at h
    have e:=pow_le_pow_left₀ (norm_nonneg _) h 2
    exact half_sq_price e (cW n A0.2.2.2.2.2.1 (E' y))
  have mM:Measurable M:=((W (bodyRow n)).continuous.measurable.comp mE).sub (mu.const_smul (1/2:ℝ))
  have pay:=V0903ClockProjectedEnergy.actual P ν T mT em (V ∘ Prod.fst) iV M mM law wce
  constructor
  · rw [pay,←lintegral_const_mul _ (mM.norm.pow_const 2).ennreal_ofReal]
    exact lintegral_mono (fun y=>by rw [←ENNReal.ofReal_mul h₁]; exact ENNReal.ofReal_le_ofReal (bound y))
  · have same : P[position f J ∘ Prod.fst|(MeasurableSpace.comap T inferInstance)]=ᵐ[P] U' ∘ em.symm ∘ T:=by
      simpa only [U',Function.comp_def,show ∀x:B,pack (em.symm x)=x from em.apply_symm_apply] using pce
    have eU:=V0903ClockProjectedEnergy.actual P ν T mT em (position f J ∘ Prod.fst)
      (ilu.comp_fst γ) U' mu law same
    constructor
    · rw [eU]
      exact lintegral_mono (fun y=>ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (sq_nonneg _)))
    · refine ⟨?_,fun _=>⟨(memLp_map_measure_iff cu.aestronglyMeasurable mT.aemeasurable).2 iun,pce⟩⟩
      let F:=momentum f (act η-ldir η)
      let L:=fun y:S=>W η (E' y)
      have if' :MemLp F 2 μ:=(aold.1 (act η-ldir η)).2.mono_exponent (by norm_num)
      have mL:Measurable L:=(W η).continuous.measurable.comp mE
      have eF:P[F ∘ Prod.fst|(MeasurableSpace.comap T inferInstance)]=ᵐ[P] L ∘ em.symm ∘ T:=by
        have h:P[F ∘ Prod.fst|(MeasurableSpace.comap T inferInstance)]=ᵐ[P] F0 (g ∘ unpack) η R ∘ T:=(pos law iun ifv).2
        exact h.trans (ae_of_all _ (fun z=>fv (T z)))
      have pf':=V0903ClockProjectedEnergy.actual P ν T mT em (F ∘ Prod.fst)
        (if'.comp_fst γ) L mL law eF
      have b:(bodyRow (act η))=η:=funext (fun j=>by
        change spareCompletion η j.castSucc=η j
        exact Fin.snoc_castSucc _ _ j)
      have nn(G:S→X):0≤cost P T (G ∘ Prod.fst):=integral_nonneg (fun _=>sq_nonneg _)
      rw [ENNReal.ofReal_add (nn _) (nn _),eU,pf',←lintegral_add_left (mu.norm.pow_const 2).ennreal_ofReal _]
      apply lintegral_mono
      intro y
      change ENNReal.ofReal (‖U' y‖^2)+ENNReal.ofReal (‖L y‖^2) ≤ ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2)
      rw [←ENNReal.ofReal_add (sq_nonneg ‖U' y‖) (sq_nonneg ‖L y‖)]
      apply ENNReal.ofReal_le_ofReal
      have c:=cW (act η) A0.1 (E' y)
      rw [b] at c
      exact add_le_add le_rfl c

theorem actual (μ:Measure S)[IsProbabilityMeasure μ](hm:ExponentialSquareMoment.HasMoment μ)
    (f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀y,0<f y)(lf:μ=densityLaw (vol d (m+1)) f)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J:X→ℝ)(dJ:ContDiff ℝ 2 J){Lj:NNReal}(lj:LipschitzWith Lj (gradient J))
    (η:Fin m→ℝ)(j:Fin m)(mass:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (C:S≃S)(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (sp:∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (tr:∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w):
    let n:=ncol η j
    let a:=spareCompletion η
    let b:=observedColumn a (Fin.last m) (precisionGain p)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (m+1)) g
    let T:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last m)) η p
    let V:=fun y:S=>momentum f n y-(1/2:ℝ) • position f J y
    let U':=fun y:S=>U (g ∘ unpack) J (pack y)
    let E':=E g J k p b C
    (μ.prod γ).map T=ν.map pack →
    ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) T (V ∘ Prod.fst))≤
      ∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν:=by
  intro _ _ _ _ _ _ _ _ _ law
  exact (bundle μ hm f df pf lf h4 J dJ lj η j mass hp k hk pk C cc ic sp tr law).1

theorem position (μ:Measure S)[IsProbabilityMeasure μ](hm:ExponentialSquareMoment.HasMoment μ)
    (f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀y,0<f y)(lf:μ=densityLaw (vol d (m+1)) f)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J:X→ℝ)(dJ:ContDiff ℝ 2 J){Lj:NNReal}(lj:LipschitzWith Lj (gradient J))
    (η:Fin m→ℝ)(j:Fin m)(mass:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (C:S≃S)(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (sp:∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (tr:∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w):
    let n:=ncol η j
    let a:=spareCompletion η
    let b:=observedColumn a (Fin.last m) (precisionGain p)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (m+1)) g
    let T:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last m)) η p
    let _V:=fun y:S=>momentum f n y-(1/2:ℝ) • position f J y
    let U':=fun y:S=>U (g ∘ unpack) J (pack y)
    let E':=E g J k p b C
    (μ.prod γ).map T=ν.map pack →
    ENNReal.ofReal (cost (μ.prod γ) T (position f J ∘ Prod.fst))≤
      ∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν:=by
  intro _ _ _ _ _ _ _ _ _ law
  exact (bundle μ hm f df pf lf h4 J dJ lj η j mass hp k hk pk C cc ic sp tr law).2.1

theorem noisyRows (μ:Measure S)[IsProbabilityMeasure μ](hm:ExponentialSquareMoment.HasMoment μ)
    (f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀y,0<f y)(lf:μ=densityLaw (vol d (m+1)) f)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J:X→ℝ)(dJ:ContDiff ℝ 2 J){Lj:NNReal}(lj:LipschitzWith Lj (gradient J))
    (η:Fin m→ℝ)(j:Fin m)(mass:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (C:S≃S)(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (sp:∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (tr:∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w):
    let n:=ncol η j
    let a:=spareCompletion η
    let b:=observedColumn a (Fin.last m) (precisionGain p)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (m+1)) g
    let T:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last m)) η p
    let _V:=fun y:S=>momentum f n y-(1/2:ℝ) • VisitTerminalOriginalPhaseVectors.position f J y
    let U':=fun y:S=>U (g ∘ unpack) J (pack y)
    let E':=E g J k p b C
    (μ.prod γ).map T=ν.map pack →
    ENNReal.ofReal (cost (μ.prod γ) T (VisitTerminalOriginalPhaseVectors.position f J ∘ Prod.fst)+
      cost (μ.prod γ) T (momentum f (act η-ldir η) ∘ Prod.fst))≤
      ∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν:=by
  intro _ _ _ _ _ _ _ _ _ law
  exact (bundle μ hm f df pf lf h4 J dJ lj η j mass hp k hk pk C cc ic sp tr law).2.2.1

theorem projected (μ:Measure S)[IsProbabilityMeasure μ](hm:ExponentialSquareMoment.HasMoment μ)
    (f:S→ℝ)(df:ContDiff ℝ 2 f)(pf:∀y,0<f y)(lf:μ=densityLaw (vol d (m+1)) f)
    (h4:VisitPostChartFourthTransport.fourth μ f≠⊤)
    (J:X→ℝ)(dJ:ContDiff ℝ 2 J){Lj:NNReal}(lj:LipschitzWith Lj (gradient J))
    (η:Fin m→ℝ)(j:Fin m)(mass:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (C:S≃S)(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (sp:∀y,peek (Fin.last m) (C y)=peek (Fin.last m) y)
    (tr:∀y w,C (y+atom (Fin.last m) w)=C y+atom (Fin.last m) w):
    let n:=ncol η j
    let a:=spareCompletion η
    let b:=observedColumn a (Fin.last m) (precisionGain p)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (m+1)) g
    let T:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last m)) η p
    let _V:=fun y:S=>momentum f n y-(1/2:ℝ) • VisitTerminalOriginalPhaseVectors.position f J y
    let U':=fun y:S=>U (g ∘ unpack) J (pack y)
    let E':=E g J k p b C
    (μ.prod γ).map T=ν.map pack →
    ((∫⁻y,ENNReal.ofReal (‖U' y‖^2+‖E' y‖^2) ∂ν)≠⊤ →
      MemLp (U (g ∘ unpack) J) 2 ((μ.prod γ).map T) ∧
      (μ.prod γ)[VisitTerminalOriginalPhaseVectors.position f J ∘ Prod.fst|MeasurableSpace.comap T inferInstance]=ᵐ[μ.prod γ]
        U (g ∘ unpack) J ∘ T):=by
  intro _ _ _ _ _ _ _ _ _ law
  exact (bundle μ hm f df pf lf h4 J dJ lj η j mass hp k hk pk C cc ic sp tr law).2.2.2


end
end ColdStartV13.V0903QuantitativeSecondPrice
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondPrice.F0_is_read
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondPrice.actual

#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondPrice.position

#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondPrice.noisyRows

#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondPrice.projected

#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondPrice.bundle
#print axioms ColdStartV13.V0903QuantitativeSecondPrice.actual
#print axioms ColdStartV13.V0903QuantitativeSecondPrice.bundle
