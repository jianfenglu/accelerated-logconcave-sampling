import ColdStartV13.V0903TimeCoupledVector
import ColdStartV13.V0903TimePhysicalRead
import ColdStartV13.V0903DiagonalRawVelocity

namespace ColdStartV13.V0903TimeNativeRows
open Real MeasureTheory ProbabilityTheory WithLp ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitTerminalPaddedFrame (C act ncol)
open VisitTerminalFrozenSide (slot side erase)
open VisitTerminalOriginalRead (bank)
open VisitTerminalBPPaddedMomentum (New)
open VisitTerminalBetaFlatWeakFrame (Tape Obs line read)
open VisitTerminalBetaFlatWeakVectorField (field pin)
open VisitTerminalBetaFreshRecoverOld (old old_pack)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitFiniteGaussianProjection (TameRatio)
open RelativeDeBruijn (densityLaw)
open VisitSubarrayCoordinates (spareCompletion)
open V0903TimePhysicalKL (fullRead fullRead_apply reads_smooth)
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "A" => (S×X)×X
local notation "G" => (X×New m d)×X
local notation "O" => (X×X)×X

theorem clock (η:ℝ→Fin m→ℝ) (i:Fin m) (s β:ℝ) (hη:ContDiffAt ℝ 1 η s)
    (hc:ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s) (mass:∑j,(η s j)^2<1) (z:A) :
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    let B := bank m d z
    deriv (fun t=>fullRead (d:=d) (η t) i β) s z=((0,B (deriv n s)),β • B (deriv e s)) := by
  intro e n B
  obtain ⟨ce,cn,_,_⟩ := V0903PhysicalTimeFrame.jets η i (fun j=>(contDiffAt_pi.1 hη j).differentiableAt one_ne_zero) mass
  have dN := B.hasFDerivAt.comp_hasDerivAt s cn.hasDerivAt
  have dO := ((B.hasFDerivAt.comp_hasDerivAt s ce.hasDerivAt).const_smul β).add_const (sqrt (1-β^2) • z.2)
  have trueD := ((hasDerivAt_const s z.1.1.1).prodMk dN).prodMk dO
  have ca := (reads_smooth (d:=d) η i β s hη hc).1
  have dT := (apply ℝ O z).hasFDerivAt.comp_hasDerivAt s (ca.differentiableAt one_ne_zero).hasDerivAt
  apply dT.unique (trueD.congr_of_eventuallyEq ?_)
  exact Filter.Eventually.of_forall fun t=>by
    change fullRead (η t) i β z=((z.1.1.1,B (n t)),β • B (e t)+sqrt (1-β^2) • z.2)
    rw [fullRead_apply]
    change _=((z.1.1.1,bank m d z (n t)),β • bank m d z (e t)+sqrt (1-β^2) • z.2)
    rw [erase,erase];rfl

/-- On the original two-draw law the unbounded raw clock row can be
replaced, under one compact test, by the matched native unit relative
score rows. The padded score version is introduced only in the proof
and is pulled back pointwise before integration on this physical tape. -/
theorem original (μ:Measure S) [IsProbabilityMeasure μ] (f:S→ℝ) (law:μ=densityLaw (vol d (m+1)) f)
    (hf:ContDiff ℝ 2 f) (pf:∀x,0<f x) (ht:TameRatio f 1)
    (η:ℝ→Fin m→ℝ) (i:Fin m) (s β:ℝ) (hη:ContDiffAt ℝ 1 η s)
    (hc:ContDiffAt ℝ 1 (fun t=>spareCompletion (η t)) s) (mass:∑j,(η s j)^2<1)
    (φ : O→ℝ) (hφ : ContDiff ℝ 2 φ) (K:ℝ) (hD : ∀y,‖fderiv ℝ φ y‖≤K ∧ ‖fderiv ℝ (fderiv ℝ φ) y‖≤K) :
    let T := fun t=>fullRead (d:=d) (η t) i β
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    let P := (μ.prod (stdGaussian X)).prod (stdGaussian X)
    (∫z,fderiv ℝ φ (T s z) (deriv T s z) ∂P)=
      (∫z,fderiv ℝ φ (T s z) ((0,momentum f (deriv n s) z.1.1),momentum f (β • deriv e s) z.1.1) ∂P) := by
  intro T e n P
  let p := VisitTerminalBetaFullNativeB0Law.pack m d
  let ν := (volume : Measure X).prod (volume : Measure (New m d))
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (vol d (m+1)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨q,hq,cq,pq,tq⟩ := (VisitTerminalBetaFullNativeB0Law.actual _ μ f law hf pf ht).2
  let : IsProbabilityMeasure (densityLaw ν q) :=by
    rw [←hq];exact (Measure.isProbabilityMeasure_map_iff p.continuous.measurable.aemeasurable).2 inferInstance
  let U := Prod.map p (_root_.id:X→X)
  let γ := stdGaussian X
  let Q := (densityLaw ν q).prod γ
  let S₀ := read (Y:=X) (J:=Fin d) (n s) (β • e s,sqrt (1-β^2))
  have uM : Measurable U := p.continuous.measurable.prodMap measurable_id
  have uQ : P.map U=Q := by
    dsimp only [Q];rw [←hq]
    simpa only [P,U,γ,Measure.map_id] using (Measure.map_prod_map (μ.prod γ) γ p.continuous.measurable measurable_id).symm
  have hz (r:C m) (w:A) : line (Y:=X) (J:=Fin d) (r,0) (U w)=bank m d w r := by
    rw [VisitTerminalBetaFlatWeakFrame.line_apply,zero_smul,add_zero,erase]
    exact VisitTerminalBetaPaddedFreshRows.actual r w.1
  have obs (z:A) : S₀ (U z)=T s z := by
    change S₀ (U z)=fullRead (η s) i β z
    rw [fullRead_apply]
    change ((z.1.1.1,(VisitTerminalComplementLift.lift (n s)).adjoint (p z.1).2),
      (VisitTerminalComplementLift.lift (β • e s)).adjoint (p z.1).2+sqrt (1-β^2) • z.2)=_
    have row (r:C m):
        (VisitTerminalComplementLift.lift (J:=Fin d) r).adjoint (p z.1).2=slot r z.1:=
      VisitTerminalBetaPaddedFreshRows.actual r z.1
    rw [row,row]
    change ((z.1.1.1,slot (n s) z.1),slot (β • e s) z.1+sqrt (1-β^2) • z.2)=
      ((z.1.1.1,slot (n s) z.1),β • slot (e s) z.1+sqrt (1-β^2) • z.2)
    rw [←erase z.1 z.2 (β • e s),←erase z.1 z.2 (e s),map_smul]
  have field' (r:C m) (z:A) : field q (U z) r=momentum f r z.1.1 := by
    have hh := V0903DiagonalRawVelocity.actual μ f law hf pf ht q cq.continuous pq hq (U z) r
    exact hh.trans (congrArg (momentum f r) (old_pack z.1))
  have dS := V0903PhysicalTimeFrame.actual_skew η i (fun j=>(contDiffAt_pi.1 hη j).differentiableAt one_ne_zero) mass
  have gm := VisitTerminalBetaGaussianMassMeasure.prod (volume : Measure X) (volume : Measure (New m d))
    VisitTerminalBetaGaussianMassMeasure.haar VisitTerminalBetaGaussianMassMeasure.haar
  have H := V0903TimeCoupledVector.actual ν gm q tq (n s) (e s) (deriv n s) (deriv e s) β (sqrt (1-β^2))
    dS.1 dS.2.1 dS.2.2 φ hφ K hD
  let dn := deriv n s
  let de := β • deriv e s
  let A₀ := fun z:G=>fderiv ℝ φ (S₀ z) ((0,line (dn,0) z),line (de,0) z)
  let A₁ := fun z:G=>fderiv ℝ φ (S₀ z) ((0,field q z dn),field q z de)
  have cA (r:C m) : Continuous (fun z:G=>field q z r) := by
    have dq := (cq.log (fun y=>(pq y).ne')).continuous_fderiv (by norm_num)
    exact ((adjoint.continuous.comp ((dq.comp continuous_fst).clm_comp continuous_const)).clm_apply continuous_const).add
      ((VisitTerminalComplementLift.lift (J:=Fin d) r).adjoint.continuous.comp (continuous_snd.comp continuous_fst))
  have c := (hφ.continuous_fderiv (by norm_num)).comp S₀.continuous
  have c₀ : Continuous A₀ := c.clm_apply ((continuous_const.prodMk (line (dn,0)).continuous).prodMk (line (de,0)).continuous)
  have c₁ : Continuous A₁ := c.clm_apply ((continuous_const.prodMk (cA dn)).prodMk (cA de))
  change (∫z,A₀ z ∂Q)=(∫z,A₁ z ∂Q) at H
  rw [←uQ,integral_map uM.aemeasurable c₀.aestronglyMeasurable,integral_map uM.aemeasurable c₁.aestronglyMeasurable] at H
  change (∫z,A₀ (U z) ∂P)=(∫z,A₁ (U z) ∂P) at H
  have r₁ (z:A) : A₀ (U z)=fderiv ℝ φ (T s z) (deriv T s z) := by
    dsimp only [A₀];rw [obs,hz,hz,clock η i s β hη hc mass,map_smul]
  have r₂ (z:A) : A₁ (U z)=fderiv ℝ φ (T s z) ((0,momentum f dn z.1.1),momentum f de z.1.1) := by
    dsimp only [A₁];rw [obs,field',field']
  simpa only [r₁,r₂] using H
end
end ColdStartV13.V0903TimeNativeRows
#assert_standard_axioms ColdStartV13.V0903TimeNativeRows.original
