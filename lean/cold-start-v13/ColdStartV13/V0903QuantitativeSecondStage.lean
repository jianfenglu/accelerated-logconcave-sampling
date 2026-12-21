import ColdStartV13.V0903ClockShearReassociate
import ColdStartV13.V0903QuantitativeSecondDensity
import ColdStartV13.V0903QuantitativeLowerScore
import ColdStartV13.VisitTerminalNativeUpperReadFields
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! The actual lower terminal KL decomposition with its transverse mark,
priced on the original single-spare finite (p+2) observation. This is
a conditional LSI followed by the stock lower-to-upper Gaussian factor;
the post-shear position-score estimate is not used to infer a KL price. -/
namespace ColdStartV13.V0903QuantitativeSecondStage
open Real MeasureTheory ProbabilityTheory InformationTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (C act ldir ncol rho dirs)
open VisitTerminalFrozenSide (side pair readout)
open VisitTerminalRowLikelihood (var)
open VisitTerminalCalibratedDirect (lo hi)
open VisitTerminalRankLift (gain)
open VisitTerminalFixedHClock (noiseSD)
open VisitTerminalOriginalRead (Raw pack)
open VisitTerminalNativePacking (chart)
open VisitTerminalOriginalPhaseVectors (momentum position)
open VisitTerminalSecondProjectionActual (Q)
open VisitTerminalShearFibreScore (relativeJoint)
open VisitTerminalShearActualDensity (move)
open VisitTerminalProjectedLaw (cost)
open VisitNativeTraceRead (peek)
open VisitFiniteGaussianProjection (TameRatio)
open VisitPostChartFourthTransport (fourth)
open V0903QuantitativeLowerScore (kept vector)
open RelativeDeBruijn (densityLaw)
open ExponentialSquareMoment (HasMoment)
open GibbsCurvature (gibbs)
open scoped ContDiff ENNReal MeasureTheory
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "O" => X×(X×X)
local notation "A" => Raw m d
local notation "γ" => stdGaussian X

/-- The smooth positive density of the original lower kept tape. This is
the exact result of QuantitativeSecondDensity.actual on the same sampler
and finite precision, not a different density/law. -/
def LowerDensity (μ : Measure S) (η : Fin m→ℝ) (i : Fin m) (p : ℝ) : Prop :=
  let P:=(μ.prod γ).prod γ
  let L:=lo (fun z:S=>z.1) (fun z j=>peek j.castSucc z) (peek (Fin.last m)) η i 0 p
  let M:=((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)
  ∃F:(X×X)×X→ℝ,P.map L=densityLaw M F ∧ ContDiff ℝ ∞ F ∧ (∀w,0<F w) ∧
    (∃B₀≥0,∃u>0,∀w,F w≤B₀*exp (-u*‖w‖^2)) ∧
    ∃K≥0,∃r:ℕ,∀w,‖fderiv ℝ (log ∘ F) w‖≤K*(1+‖w‖)^r

set_option maxHeartbeats 4200000 in
theorem actual_of_density [Nonempty (Fin d)] (μ:Measure S)[IsProbabilityMeasure μ] (hm:HasMoment μ)
    (f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)(cf:ContDiff ℝ ω f)(pf:∀z,0<f z)
    (h4:fourth μ f≠⊤)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (J:X→ℝ)(dj:ContDiff ℝ 1 J)(conv:ConvexOn ℝ Set.univ J)(iz:Integrable (fun w=>exp (-J w)) volume)
    {Lj:NNReal}(lj:LipschitzWith Lj (gradient J))(c:ℝ) (readDensity : LowerDensity μ η i p):
    let n:=ncol η i
    let P:=(μ.prod γ).prod γ
    let Y:=fun z:S=>z.1
    let rows₀:=fun z:S=>fun j:Fin m=>peek j.castSucc z
    let S₁:=peek (Fin.last m) (d:=d)
    let L:=lo Y rows₀ S₁ η i 0 p
    let H:=hi Y rows₀ S₁ η (p+2)
    let prior:=gibbs J
    let _ref:=prior.prod ((γ).prod γ)
    let R:=((prior.prod γ).prod γ)
    let V:=fun z:S=>momentum f n z-c • position f J z
    let s:=fun z:(X×X)×X=>(z.1.1+c • z.1.2,z.2)
    ∃D:ℝ≥0∞,klDiv (P.map L) R=
      klDiv (P.map (s ∘ L)) ((R.map s))+D ∧
      D≤ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) H (V ∘ Prod.fst)):=by
  intro n P Y rows₀ S₁ L H prior ref R V s
  let θ:=gain p
  let χ:=(rho η)⁻¹^2
  let σ:=noiseSD χ 0 p
  let T:=kept (d:=d) n (act η) θ σ
  let e:=(MeasurableEquiv.prodAssoc : (X×X)×X≃ᵐO)
  let E:=(V0903ClockShearReassociate.right («X»:=X)).toContinuousLinearEquiv
  let M:=((volume:Measure X).prod (volume:Measure X)).prod (volume:Measure X)
  let N:Measure O:=(volume:Measure X).prod ((volume:Measure X).prod (volume:Measure X))
  have et : (T:_→_)=e ∘ L := by
    funext z
    have h:=VisitTerminalFrozenSide.readout (act η) (ldir η) n χ p 0 z.1 z.2
    have hl:=VisitTerminalOriginalReadSameLo.actual η i 0 p z
    have proj:VisitTerminalReadGeometry.path (ldir η) (act η) χ p 0=(θ • act η,σ):=by
      simp only [VisitTerminalReadGeometry.path,zero_smul,add_zero];rfl
    rw [proj] at h
    exact h.trans (congrArg e hl)
  have ml:Measurable L:=by
    rw [show L=e.symm ∘ ⇑T by funext z; exact (congrArg e.symm (congrFun et z)).symm]
    exact e.symm.measurable.comp T.continuous.measurable
  have mQ : P.map T=(P.map L).map e:=by rw [et,←Measure.map_map e.measurable ml]
  obtain ⟨g,lawg,cg,pg,⟨C,_,u,hu,ub⟩,K,hK,r,jr⟩:=
    readDensity
  let G:=g ∘ E.symm
  have lg:P.map T=densityLaw N G:=by
    rw [mQ,lawg]
    exact V0903ClockShearReassociate.law (volume:Measure X) g cg.continuous.measurable
  have cG:ContDiff ℝ 2 G:=(cg.comp E.symm.contDiff).of_le (by simp)
  have pG (z:O):0<G z:=pg _
  have normE (z:O):‖E.symm z‖=‖z‖:=
    (V0903ClockShearReassociate.right («X»:=X)).symm.norm_map z
  have Gupper(z:O):G z≤C*exp (-u*‖z‖^2):=by simpa only [G,Function.comp_apply,normE] using ub (E.symm z)
  have jG(z:O):‖fderiv ℝ (log ∘ G) z‖≤K*(1+‖z‖)^r:=by
    exact V0903ClockShearReassociate.slope (log ∘ g) ((cg.log (fun y=>(pg y).ne')).differentiable (by simp)) r jr z
  have prob:IsProbabilityMeasure (P.map T):=(Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 inferInstance
  let := prob
  have split:=VisitTerminalSecondProjectionActual.actual (P.map T) G (cG.of_le (by norm_num)) pG lg hu Gupper J dj conv iz c
  obtain ⟨D,dKL,dCost,_⟩:=split
  let vf:=fun z:A=>V z.1.1
  have src:=V0903QuantitativeLowerScore.actual μ hm f lf (cf.of_le (by simp)) pf h4 η i mass θ σ c
    G cG pG J dj.differentiable_one lj hK r jG lg
  have dC : D≤ENNReal.ofReal (1/2)*ENNReal.ofReal (cost P L vf):=by
    apply dCost.trans
    apply mul_le_mul_right
    let Z:=vector G J c
    have mZ:Measurable Z:=by
      unfold Z vector
      exact (toDual ℝ X).symm.continuous.measurable.comp
        (((ContinuousLinearMap.compL ℝ X O ℝ).flip (Q («O»:=X) c)).continuous.measurable.comp
          (measurable_fderiv ℝ _))
    have normq(z:O):‖(fderiv ℝ (relativeJoint G J) z).comp (Q («O»:=X) c)‖=‖Z z‖:=
      ((toDual ℝ X).symm.norm_map _).symm
    simp_rw [normq]
    rw [lintegral_map (mZ.norm.pow_const 2).ennreal_ofReal T.continuous.measurable]
    have ee:MeasurableSpace.comap T inferInstance=MeasurableSpace.comap L inferInstance:=by
      rw [et, ← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
    have proj:=src.2
    rw [ee] at proj
    have il:=OUProjection.memLp_condExp ml.comap_le src.1
    rw [cost,ofReal_integral_eq_lintegral_ofReal (il.integrable_norm_pow' (p:=2)) (ae_of_all _ fun _=>sq_nonneg _)]
    exact (lintegral_congr_ae (proj.symm.mono (fun _ h=>congrArg (fun z:X=>ENNReal.ofReal (‖z‖^2)) h))).le
  let : IsProbabilityMeasure prior:=GibbsCurvature.gibbs_probability iz
  let : IsProbabilityMeasure (P.map L):=(Measure.isProbabilityMeasure_map_iff ml.aemeasurable).2 inferInstance
  have rM : ref=R.map e:=(measurePreserving_prodAssoc prior γ γ).map_eq.symm
  have re:klDiv (P.map T) ref=klDiv (P.map L) R:=by
    rw [mQ,rM]
    apply le_antisymm (klDiv_map_le (P.map L) R e.measurable)
    have h:=klDiv_map_le ((P.map L).map e) (R.map e) e.symm.measurable
    rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable,
      show (⇑e.symm ∘ ⇑e)=id from funext e.symm_apply_apply,Measure.map_id,Measure.map_id] at h
    exact h
  have er (ν:Measure ((X×X)×X)):((ν.map e).map (move c)).fst=ν.map s:=by
    rw [Measure.fst,Measure.map_map measurable_fst (move c).measurable,
      Measure.map_map (measurable_fst.comp (move c).measurable) e.measurable];rfl
  change klDiv (P.map T) ref=klDiv (((P.map T).map (move c)).fst) ((ref.map (move c)).fst)+D at dKL
  rw [re,mQ,rM,er,er,Measure.map_map (by dsimp [s];fun_prop) ml] at dKL
  refine ⟨D,dKL,dC.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _)⟩
  have a := VisitTerminalOriginalPhaseVectors.actual μ hm f (cf.of_le (by simp)) pf h4 J lj
  have iV4 : MemLp V 4 μ := (a.1 n).2.sub (a.2.2.2.2.const_smul c)
  have iV : MemLp V 2 μ := iV4.mono_exponent (q := 4) (by norm_num)
  have cV : Continuous V := (a.1 n).1.sub (a.2.2.2.1.const_smul c)
  have mV : Measurable V := cV.measurable
  exact VisitTerminalNativeRows.actual μ Y measurable_fst η i mass rows₀
    (Measurable.of_eval (fun j : Fin m=>(peek j.castSucc).continuous.measurable)) S₁
    S₁.continuous.measurable V mV iV (h:=0) le_rfl (by norm_num) hp (by norm_num)
set_option maxHeartbeats 1600000 in
theorem actual [Nonempty (Fin d)] (μ:Measure S)[IsProbabilityMeasure μ] (hm:HasMoment μ)
    (f:S→ℝ)(lf:μ=densityLaw (vol d (m+1)) f)(cf:ContDiff ℝ ω f)(pf:∀z,0<f z)(tf:TameRatio f 1)
    (h4:fourth μ f≠⊤) (k:ℕ→ℕ)(jf:∀j,∃D≥0,∀z,‖iteratedFDeriv ℝ j f z‖≤D*(1+‖z‖)^(k j)*f z)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p)
    (J:X→ℝ)(dj:ContDiff ℝ 1 J)(conv:ConvexOn ℝ Set.univ J)(iz:Integrable (fun w=>exp (-J w)) volume)
    {Lj:NNReal}(lj:LipschitzWith Lj (gradient J))(c:ℝ):
    let n:=ncol η i
    let P:=(μ.prod γ).prod γ
    let Y:=fun z:S=>z.1
    let rows₀:=fun z:S=>fun j:Fin m=>peek j.castSucc z
    let S₁:=peek (Fin.last m) (d:=d)
    let L:=lo Y rows₀ S₁ η i 0 p
    let H:=hi Y rows₀ S₁ η (p+2)
    let prior:=gibbs J
    let _ref:=prior.prod ((γ).prod γ)
    let R:=((prior.prod γ).prod γ)
    let V:=fun z:S=>momentum f n z-c • position f J z
    let s:=fun z:(X×X)×X=>(z.1.1+c • z.1.2,z.2)
    ∃D:ℝ≥0∞,klDiv (P.map L) R=
      klDiv (P.map (s ∘ L)) ((R.map s))+D ∧
      D≤ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) H (V ∘ Prod.fst)) :=
  actual_of_density μ hm f lf cf pf h4 η i mass hp J dj conv iz lj c
    (V0903QuantitativeSecondDensity.actual μ f lf cf pf tf k jf η i mass hp)

end
end ColdStartV13.V0903QuantitativeSecondStage
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondStage.actual_of_density
#assert_standard_axioms ColdStartV13.V0903QuantitativeSecondStage.actual
