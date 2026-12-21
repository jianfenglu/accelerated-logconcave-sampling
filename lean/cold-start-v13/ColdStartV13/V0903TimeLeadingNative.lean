import ColdStartV13.V0903TimeScoreCoordinates
import ColdStartV13.V0903TimeLeadingScore
import ColdStartV13.V0903TimeNativeRows
import ColdStartV13.ConditionalLawMap
import ColdStartV13.VisitTerminalNativeWholeScoreVectorProjection

namespace ColdStartV13.V0903TimeLeadingNative
open Real MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (act ncol dirs)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalBPPaddedMomentum (New)
open VisitTerminalBetaFlatWeakFrame (read)
open VisitTerminalBetaFlatWeakVectorField (field)
open VisitTerminalFrozenSide (erase)
open VisitTerminalBetaFreshRecoverOld (old old_pack)
open VisitFiniteGaussianProjection (TameRatio)
open VisitComplementDensity (pairDensity)
open RelativeDeBruijn (densityLaw logRatio)
open V0903TimePhysicalKL (fullRead fullRead_apply)
open scoped ContDiff MeasureTheory
noncomputable section
variable {d m:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Z" => (S×X)×X
local notation "A" => (X×X)×X
local notation "Flat" => (X×New m d)×X
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]

open V0903TimeScoreCoordinates (mark mark_apply)

/-- As an a.e. vector identity on the genuine original (old,G₀,G) law,
the O-score of either post-read is β times the conditional original
e-row. The finite-dimensional packing is removed by exact measured
pullback; no independence of old position and momentum is assumed. -/
theorem actual (μ:Measure S)[IsProbabilityMeasure μ](f:S→ℝ)(hμ:μ=densityLaw (vol d (m+1)) f)
    (cf:ContDiff ℝ 2 f)(pf:∀x,0<f x)(tf:TameRatio f 1)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){β:ℝ}(β₂:β^2<1)
    (D:A→L[ℝ]E)(O:E→L[ℝ]X)(L:X→L[ℝ]E)(ho:∀z,O (D z)=z.2)(col:∀v,D ((0,0),v)=L v)
    (ν:Measure E)[ν.IsAddHaarMeasure](p q:E→ℝ)(cp:ContDiff ℝ 2 p)(pp:∀x,0<p x)(cq:ContDiff ℝ 2 q)(pq:∀x,0<q x)
    (hq:∀y v,fderiv ℝ (log ∘ q) y (L v)= -inner ℝ v (O y))
    (W:MemLp (mark (logRatio p q) L) 2 (densityLaw ν p))
    (o₂:MemLp O 2 (densityLaw ν p))(m₂:MemLp (momentum f (act η)) 2 μ) :
    let γ:=stdGaussian X
    let P:=(μ.prod γ).prod γ
    let T:=D.comp (fullRead (d:=d) η i β)
    P.map T=densityLaw ν p →
    (fun z=>mark (logRatio p q) L (T z))=ᵐ[P]
      (fun z=>β • P[(fun w:Z=>momentum f (act η) w.1.1)|MeasurableSpace.comap T inferInstance] z) := by
  intro γ P T wt
  let P₀:=VisitTerminalBetaFullNativeB0Law.pack m d
  let U:=Prod.map P₀ (_root_.id:X→X)
  let τ:=(volume : Measure X).prod (volume : Measure (New m d))
  let baseVol:=τ.prod (volume : Measure X)
  let e:=act η
  let n:=ncol η i
  let σ:=sqrt (1-β^2)
  let A₀:=D.comp (read (Y:=X) (J:=Fin d) n (β • e,σ))
  let : (vol d (m+1)).IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : τ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let : baseVol.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨g,law,cg,pg,_⟩:=(VisitTerminalBetaFullNativeB0Law.actual _ μ f hμ cf pf tf).2
  have um:Measurable U:=P₀.continuous.measurable.prodMap measurable_id
  have up:P.map U=densityLaw baseVol (pairDensity (E:=X) g) := by
    have e₀:P.map U=(densityLaw τ g).prod γ:=by
      rw [←law]
      simpa only [U,P,γ,Measure.map_id] using (Measure.map_prod_map (μ.prod γ) γ P₀.continuous.measurable measurable_id).symm
    exact e₀.trans (VisitTerminalBetaFlatFreshLaw.actual τ g cg.continuous.measurable (fun x=>(pg x).le))
  have obs:A₀ ∘ U=T:=by
    funext z
    apply congrArg D
    change (read (Y:=X) (J:=Fin d) n (β • e,σ)) (U z)=fullRead η i β z
    rw [fullRead_apply]
    change ((z.1.1.1,(VisitTerminalComplementLift.lift n).adjoint (P₀ z.1).2),
      (VisitTerminalComplementLift.lift (β • e)).adjoint (P₀ z.1).2+σ • z.2)=_
    have row (r:VisitTerminalPaddedFrame.C m):
        (VisitTerminalComplementLift.lift (J:=Fin d) r).adjoint (P₀ z.1).2=VisitTerminalFrozenSide.slot r z.1:=
      VisitTerminalBetaPaddedFreshRows.actual r z.1
    rw [row,row]
    change ((_,_),VisitTerminalFrozenSide.slot (β • e) z.1+σ • z.2)=
      ((z.1.1.1,VisitTerminalFrozenSide.slot n z.1),β • VisitTerminalFrozenSide.slot e z.1+σ • z.2)
    rw [←erase z.1 z.2 (β • e),←erase z.1 z.2 e,map_smul]
  have F (z:Z):field g (U z) e=momentum f e z.1.1 := by
    exact (V0903DiagonalRawVelocity.actual μ f hμ cf pf tf g cg.continuous pg law (U z) e).trans
      (congrArg (momentum f e) (old_pack z.1))
  let Q:=densityLaw baseVol (pairDensity (E:=X) g)
  let :IsProbabilityMeasure Q:=by
    change IsProbabilityMeasure (densityLaw baseVol _)
    rw [←up]
    exact (Measure.isProbabilityMeasure_map_iff um.aemeasurable).2 inferInstance
  let :IsProbabilityMeasure (densityLaw ν p):= wt ▸ (Measure.isProbabilityMeasure_map_iff T.continuous.measurable.aemeasurable).2 inferInstance
  have AQ:Q.map A₀=densityLaw ν p:=by change (densityLaw baseVol _).map A₀=_;rw [←up,Measure.map_map A₀.continuous.measurable um,obs,wt]
  obtain ⟨eu,_,_,_,en,_⟩:=dirs η i mass
  have ne:inner ℝ n e=0:=by rw [real_inner_comm];exact en
  have norm:β^2+σ^2=1:=by dsimp only [σ];rw [sq_sqrt (sub_pos.mpr β₂).le];ring
  have zs:MemLp (fun z:Z=>momentum f e z.1.1) 2 P:=(m₂.comp_fst γ).comp_fst γ
  have cm:Continuous (fun z:Flat=>field g z e):=by
    have ds:=(cg.log (fun z=>(pg z).ne')).continuous_fderiv (by norm_num)
    exact ((adjoint.continuous.comp ((ds.comp continuous_fst).clm_comp continuous_const)).clm_apply continuous_const).add
      ((VisitTerminalComplementLift.lift (J:=Fin d) e).adjoint.continuous.comp (continuous_snd.comp continuous_fst))
  have zq:MemLp (fun z:Flat=>field g z e) 2 Q:=by
    change MemLp _ 2 (densityLaw baseVol _)
    rw [←up]
    apply (memLp_map_measure_iff cm.aestronglyMeasurable um.aemeasurable).2
    change MemLp (fun z:Z=>field g (U z) e) 2 P
    simpa only [F] using zs
  apply VisitTerminalNativeBasisProjection.vectors P T _ (zs.integrable (by norm_num)) _ β
  intro k
  let v:=VisitActualMatrixAdjoint.std (I:=Fin d) k
  let K:=logRatio p q
  have M:Integrable (fun x:Flat=>β*inner ℝ v (field g x e)) Q:=
    ((zq.continuousLinearMap_comp (innerSL ℝ v)).integrable (by norm_num)).const_mul β
  have iW:Integrable (fun y=>fderiv ℝ K y (L v)) (densityLaw ν p):=by
    apply ((W.continuousLinearMap_comp (innerSL ℝ v)).integrable (by norm_num)).congr
    exact ae_of_all _ (fun y=>by
      change inner ℝ v (mark K L y)=fderiv ℝ K y (L v)
      exact (real_inner_comm _ _).trans (mark_apply K L y v))
  have iO:Integrable (fun y=>inner ℝ v (O y)) (densityLaw ν p):=
    (o₂.continuousLinearMap_comp (innerSL ℝ v)).integrable (by norm_num)
  have eq:=V0903TimeLeadingScore.flat baseVol ν g cg pg p q cp pp cq pq n e β σ eu ne norm D O L ho col v (fun y=>hq y v) AQ M iW iO
  have tr:=ConditionalLawMap.condExp_pullback P um A₀.continuous.measurable (up.symm ▸ M) (up.symm ▸ eq.symm)
  have hh: (fun x:Flat=>β*inner ℝ v (field g x e)) ∘ U=β • (fun w:Z=>inner ℝ (momentum f e w.1.1) v):=by
    funext z; simp only [Function.comp_apply,F,Pi.smul_apply,smul_eq_mul,real_inner_comm v]
  rw [obs,hh] at tr
  filter_upwards [tr,condExp_smul (μ:=P) β (fun w:Z=>inner ℝ (momentum f e w.1.1) v) (MeasurableSpace.comap T inferInstance)] with z hz hβ
  change inner ℝ (mark K L (T z)) v=_
  rw [mark_apply,←show A₀ (U z)=T z from congrFun obs z]
  exact hz.trans hβ
end
end ColdStartV13.V0903TimeLeadingNative
#assert_standard_axioms ColdStartV13.V0903TimeLeadingNative.actual
