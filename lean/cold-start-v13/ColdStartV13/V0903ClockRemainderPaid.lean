import ColdStartV13.V0903ClockRemainderActualTransport
import ColdStartV13.V0903ClockRemainderActualE
import ColdStartV13.V0903ClockPhysicalUpperLaw
import ColdStartV13.V0903ClockRemainderOmega
import ColdStartV13.V0903ClockRemainderPacking
import ColdStartV13.V0903ClockTameMoments
import ColdStartV13.V0903ClockPhysicalAxes
import ColdStartV13.V0903ClockRemainderNativeBracket
import ColdStartV13.VisitStackAuxiliaryFixedLengthNativeMark
import ColdStartV13.VisitStackAuxiliaryFixedLengthMomentumEnergy

/-! For the genuine original physical-clock source, one finite-p comparison
with the entire wide bill, including the E and R terms conditioned on Bp.
On the only nontrivial branch, finiteness of the actual Ω charge itself
justifies the regressions, without assuming an unknown error is in L². -/
namespace ColdStartV13.V0903ClockRemainderPaid
open Set MeasureTheory ProbabilityTheory Real InformationTheory
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (atom peek)
open VisitSparePhysical (precisionGain)
open VisitSubarrayCoordinates (spareCompletion)
open VisitTerminalActualUpperLaw (Block pack unpack equiv)
open VisitTerminalCalibratedDirect (hi)
open VisitTerminalPaddedFrame (act ldir init)
open VisitTerminalOriginalPhaseVectors (momentum)
open VisitTerminalProjectedLaw (cost)
open VisitFiniteGaussianProjection (TameRatio)
open VisitStackAuxiliaryFullLabels (M)
open VisitJointPhaseWhite (Joint)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw full)
open VisitChartDivergence (push)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitCoefficientPhysicalPath (retained_mass mass)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitStackAuxiliaryFixedLengthObservedLaw (observed)
open VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open VisitComplementDensity (stdDensity stdDensity_contDiff stdDensity_pos)
open VisitStackAuxiliaryBPAmbientScore (rel)
open V0903QuantitativeArray (E)
open V0903ClockRemainderJacobian (matrix)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal
noncomputable section
variable {d h:ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

private theorem l2_of_energy {S V:Type*}[MeasurableSpace S][NormedAddCommGroup V]
    {μ:Measure S}{G:S→V}(mG:AEStronglyMeasurable G μ)
    (h:(∫⁻y,ENNReal.ofReal (‖G y‖^2) ∂μ)≠⊤):MemLp G 2 μ:=
  (memLp_two_iff_integrable_sq_norm mG).2
    ((lintegral_ofReal_ne_top_iff_integrable (((continuous_id : Continuous (id : ℝ→ℝ)).pow 2).comp_aestronglyMeasurable mG.norm)
      (ae_of_all _ (fun _=>sq_nonneg _))).1 h)

set_option maxHeartbeats 1050000 in
theorem at_precision (D:Data d)(eq:D.H=h+1)(Λ:Measure (X×X))[IsProbabilityMeasure Λ]
    (P:Measure X)[IsProbabilityMeasure P](hKL:klDiv Λ (P.prod γ)≠⊤)(ζ:Reduction D.p D.H)
    {s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(hp:10≤p)
    (k₁ k:Joint X→ℝ)(hk₁:ContDiff ℝ 2 k₁)(pk₁:∀x,0<k₁ x)(hk:ContDiff ℝ 2 k)(pk:∀x,0<k x)
    (lk:(momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map
      (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) k)
    (J:X→ℝ)(hJ:ContDiff ℝ 2 J)
    (C₀ C:State d (M D.p h)≃State d (M D.p h))(h₀:Differentiable ℝ C₀)
    (hc:ContDiff ℝ 3 C)(hiC:ContDiff ℝ 3 C.symm){L:NNReal}(hl:LipschitzWith L C)
    (shear:⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀)
    (ps:∀y,peek (Fin.last _) (C y)=peek (Fin.last _) y)
    (pt:∀y w,C (y+atom (Fin.last _) w)=C y+atom (Fin.last _) w)
    (u v:Fin (M D.p h)→ℝ)(hu:∀i,i≠Fin.last _→u i=v i):
    let S:=State d (M D.p h)
    let η:=physicalCoeffs (eq ▸ ζ : Reduction D.p (h+1)) s
    let e:=spareCompletion η
    let f:=obs C (raw k₁ e)
    let μ:=(V0903TimeOriginalFamily.fill Λ e).map C
    let O:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last _)) η p
    let Z:=momentum f (ldir η)
    let R:=fun y=>(push C (full k₁ e v) y).2-lift v (Z y)
    let T:=fun y=>V0903ClockBodyTensor.pack fun i=>momentum f (init i) y-inner ℝ (init i) (act η) • Z y
    let RR:=cost (μ.prod γ) O (fun z=>V0903ClockRemainderPacking.pad (R z.1))
    let EE:=cost (μ.prod γ) O (fun z=>T z.1)
    let Ω:=V0903QuantitativeOmega.native D eq Λ ζ C₀ C J k s p u
    IsProbabilityMeasure μ → μ=densityLaw (vol d (M D.p h)) f → TameRatio f 1 →
    ENNReal.ofReal (RR+EE)≤Ω:=by
  intro S η e f μ O Z R T RR EE Ω iμ lμ tame
  by_cases hΩtop:Ω=⊤
  · rw [hΩtop];exact le_top
  have finite:Ω≠⊤:=hΩtop
  let : IsProbabilityMeasure μ:=iμ
  let ζ':Reduction D.p (h+1):=eq ▸ ζ
  let b:=column ζ' s p
  let g:=obs C (raw k b)
  let ν:=densityLaw (vol d (M D.p h)) g
  let n:=VisitActualTraceSlots.physicalCount D.p h+VisitStackAuxiliaryFullLabels.size D.p h
  let em:S≃ᵐBlock d n:=(equiv d n).toHomeomorph.toMeasurableEquiv
  let j:=Fin.last n
  let m:=vol d (M D.p h)
  let :m.IsAddHaarMeasure:=by dsimp [m,vol];infer_instance
  have den:=VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ eq hs hp k hk pk lk C hc hiC
  have dg:ContDiff ℝ 2 g:=den.2.1
  have pg:∀x,0<g x:=den.2.2
  obtain ⟨_,df,pf⟩:=VisitFullArrayChart.positive_C2_density_of_chart m C hc hiC (raw k₁ e)
    (VisitAmbientGainPDE.raw_jets k₁ hk₁ pk₁ e).1 (VisitAmbientGainPDE.raw_jets k₁ hk₁ pk₁ e).2
  have tm:ExponentialSquareMoment.HasMoment μ ∧ VisitPostChartFourthTransport.fourth μ f≠⊤:=by
    rw [lμ]; exact V0903ClockTameMoments.actual m f df tame
  have mo:Measurable O:=
    (VisitTerminalCalibratedDirect.measurable_hi (fun y:S=>y.1) measurable_fst
      (fun y i=>peek i.castSucc y) (Measurable.of_eval (fun (i:Fin n)=>(peek i.castSucc).measurable))
      (peek j) (peek j).measurable η).comp (measurable_const.prodMk measurable_id)
  have law:(μ.prod γ).map O=ν.map pack:=V0903ClockPhysicalUpperLaw.actual Λ D.p1 ζ eq hs hp k hk pk lk C hc hiC ps pt
  have pn:IsProbabilityMeasure (ν.map pack):=law ▸ (Measure.isProbabilityMeasure_map_iff (μ:=μ.prod γ) (f:=O) mo.aemeasurable).2 (inferInstance:IsProbabilityMeasure (μ.prod γ))
  let : IsProbabilityMeasure ν:=(Measure.isProbabilityMeasure_map_iff em.measurable.aemeasurable).1 pn
  have mm:mass η≤1/128:=by
    change mass (physicalCoeffs ζ' s)≤_
    rw [physical_mass]
    exact (retained_mass D.p1 ζ' s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have same(y:S):(C y).2=(C₀ y).2:=by rw [congrFun shear y];rfl
  let U:=E g J k p b C
  let W:=fun y:S=>matrix C u y (observedMark k p b C y)
  have cm:=VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C hiC.continuous k hk pk
  have mA:Continuous (V0903QuantitativeResidual.array : (X×ArraySpace (M D.p h) d→L[ℝ]ℝ)→ArraySpace (M D.p h) d):=by
    unfold V0903QuantitativeResidual.array
    fun_prop
  have mU:Measurable U:=(mA.measurable.comp (measurable_fderiv ℝ (rel g J))).sub
    (((lift (fun j=>precisionGain p*b j)).continuous.comp cm).measurable)
  have cMat:=V0903ClockRemainderJacobian.continuous_matrix C (hc.of_le (by norm_num)) hiC.continuous u
  have cW:Continuous W:=cMat.clm_apply cm
  have hΩ:=V0903ClockRemainderOmega.actual D eq Λ ζ hs hp k hk pk lk C₀ C h₀ hc hiC shear J u
    mU cW.measurable
  have hu₂:MemLp U 2 ν:=l2_of_energy mU.aestronglyMeasurable
    (ne_top_of_le_ne_top finite ((le_add_of_nonneg_right (bot_le : (0:ENNReal)≤_)).trans hΩ))
  have hZ:=VisitTerminalOriginalPhaseVectors.actual μ tm.1 f df pf tm.2 (fun _:X=>(0:ℝ)) (K:=0)
    (by simpa only [gradient_fun_const'] using (LipschitzWith.const (0:X):LipschitzWith 0 (fun _:X=>(0:X))))
  have cZ:Continuous Z:=(hZ.1 (ldir η)).1
  have z₂:MemLp Z 2 μ:=(hZ.1 (ldir η)).2.mono_exponent (by norm_num)
  have mQ:=VisitStackAuxiliaryFixedLengthMomentumEnergy.actual Λ P hKL D.p1 ζ eq hs hp C
    hc.continuous hiC.continuous k hk pk lk
  dsimp only at mQ
  rw [den.1] at mQ
  have zfinite:MemLp (observedMark k p b C) 2 ν:=l2_of_energy cm.aestronglyMeasurable
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) mQ)
  have iS:Integrable (peek j) ν:=by
    let B:=Block d n
    have hi:MemLp (id:B→B) 2 (ν.map pack):=by
      rw [←law]
      have l4:MemLp O 4 (μ.prod γ):=VisitStackAuxiliaryBPActualUpperMoments.actual μ tm.1 η p
      have l2:MemLp O 2 (μ.prod γ):=l4.mono_exponent (by norm_num)
      exact (memLp_map_measure_iff (g:=(id:B→B)) (f:=O) (μ:=μ.prod γ) continuous_id.aestronglyMeasurable mo.aemeasurable).2 l2
    let pick:=ContinuousLinearMap.snd ℝ (X×(Fin n→X)) X
    have hπ:=((hi.continuousLinearMap_comp pick).integrable (by norm_num))
    exact (integrable_map_measure pick.continuous.aestronglyMeasurable em.measurable.aemeasurable).1 hπ
  have re:=V0903ClockRemainderActualTransport.upper P (by norm_num : (0:ℝ)<1) η mm hp k₁ k hk₁ pk₁ hk pk
    C hc hiC ps pt C₀ h₀ same hl μ v u hu lμ law cZ z₂ cm.measurable (zfinite.integrable (by norm_num)) iS
  have ee:=V0903ClockRemainderActualE.upper μ f df pf lμ tm.1 tm.2 J (hJ.differentiable (by norm_num)) η mm hp
    k hk pk C hc hiC ps pt law mU (hu₂.integrable (by norm_num))
  have zid:=V0903ClockRemainderUnitZ.actual P (by norm_num : (0:ℝ)<1) η mm k₁ hk₁ pk₁ C hc hiC ps pt
  have rEq:R=fun y=>matrix C v y (Z y):=by
    funext y
    change (push C (full k₁ e v) y).2-lift v (Z y)=_
    have hz:Z=fun y:S=>VisitGainNativeSpare.momentum k₁ e (C.symm y):=zid
    rw [hz]
    exact V0903ClockRemainderJacobian.native C k₁ e v y
  have r₂:MemLp R 2 μ:=by
    rw [rEq]
    exact V0903ClockRemainderJacobian.square_integrable μ C (hc.of_le (by norm_num)) hiC.continuous hl v Z cZ z₂
  have rpay:ENNReal.ofReal RR=∫⁻y,ENNReal.ofReal (‖W y‖^2) ∂ν:=by
    have hpad:RR=cost (μ.prod γ) O (R ∘ Prod.fst):=
      V0903ClockRemainderPacking.cost_pad (μ.prod γ) O (R ∘ Prod.fst)
        ((r₂.comp_fst γ).integrable (by norm_num : 1≤(2:ENNReal)))
    calc
      _ = ENNReal.ofReal (cost (μ.prod γ) O (R ∘ Prod.fst)):=congrArg ENNReal.ofReal hpad
      _ = ∫⁻y,VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ u b k p (C₀ (C.symm y)) ∂ν:=re
      _ = _:=by
        apply lintegral_congr
        intro y
        have h:=V0903ClockRemainderNativeBill.unchanged C C₀
          (hc.differentiable (by norm_num)) h₀ same u b k p (C.symm y)
        rw [C.apply_symm_apply] at h
        exact h.symm.trans (V0903ClockRemainderNativeBill.cost_eq C u b k p y).symm
  have hRR:0≤RR:=integral_nonneg (fun _=>sq_nonneg _)
  have hEE:0≤EE:=integral_nonneg (fun _=>sq_nonneg _)
  rw [ENNReal.ofReal_add hRR hEE,add_comm,rpay]
  exact (add_le_add ee le_rfl).trans hΩ

set_option maxHeartbeats 750000 in
/-- Physical, deterministic-s version already composed with the precision shift.
The W direction is the same fixed full-tree billVector for every p and s;
the old transport in the integrand nevertheless uses the true derivative
of the completed column. Only the finite interval endpoint cap from the
all-node Ω theorem is needed. -/
theorem integrated (D:Data d)(eq:D.H=h+1)(Λ:Measure (X×X))[IsProbabilityMeasure Λ]
    (P:Measure X)[IsProbabilityMeasure P](hKL:klDiv Λ (P.prod γ)≠⊤)(ζ:Reduction D.p D.H)
    {s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(i:Fin (VisitActualTraceSlots.physicalCount D.p h+
      VisitStackAuxiliaryFullLabels.size D.p h))
    (k₁:Joint X→ℝ)(hk₁:ContDiff ℝ 2 k₁)(pk₁:∀x,0<k₁ x)
    (J:X→ℝ)(hJ:ContDiff ℝ 2 J)
    (C₀ C:State d (M D.p h)≃State d (M D.p h))(h₀:Differentiable ℝ C₀)
    (hc:ContDiff ℝ 3 C)(hiC:ContDiff ℝ 3 C.symm){Lip:NNReal}(hl:LipschitzWith Lip C)
    (shear:⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀)
    (ps:∀y,peek (Fin.last _) (C y)=peek (Fin.last _) y)
    (pt:∀y w,C (y+atom (Fin.last _) w)=C y+atom (Fin.last _) w)
    (L S₀:ℝ)(hL:1≤L)(hS:0≤S₀)(k:ℝ→Joint X→ℝ):
    let S:=State d (M D.p h)
    let ζ':Reduction D.p (h+1):=eq ▸ ζ
    let η:=physicalCoeffs ζ'
    let c:=fun t=>spareCompletion (η t)
    let e:=fun t=>act (η t)
    let n:=fun t=>VisitTerminalPaddedFrame.ncol (η t) i
    let f:=obs C (raw k₁ (c s))
    let μ:=(V0903TimeOriginalFamily.fill Λ (c s)).map C
    let z:=momentum f (ldir (η s))
    let R:=fun y=>V0903ClockRemainderPacking.pad ((push C (full k₁ (c s) (deriv c s)) y).2-lift (deriv c s) (z y))
    let E₀:=fun y=>V0903ClockBodyTensor.pack fun j=>momentum f (init j) y-inner ℝ (init j) (e s) • z y
    let low:=fun p=>V0903TimePhysicalKL.fullRead (d:=d) (η s) i (VisitTerminalRankLift.gain p)
    let G:=fun p (F:S→X)=>cost ((μ.prod γ).prod γ) (low p) (fun y=>F y.1.1)
    let Ω:=fun p=>V0903QuantitativeOmega.native D eq Λ ζ C₀ C J (k p) s p (V0903ClockPhysicalAxes.billVector ζ')
    IsProbabilityMeasure μ → μ=densityLaw (vol d (M D.p h)) f → TameRatio f 1 →
    (∀ p∈Icc 10 (VisitPrecisionAverage.endPoint L+2),ContDiff ℝ 2 (k p) ∧ (∀y,0<k p y) ∧
      (momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map
        (WithLp.toLp 2)=densityLaw (stdGaussian (Joint X)) (k p)) →
    (∀ p∈Icc 10 (VisitPrecisionAverage.endPoint L+2),Ω p≤ENNReal.ofReal ((2:ℝ)^(20*L)*S₀)) →
    (∫⁻p,ENNReal.ofReal (G p (V0903ClockRemainderSpare.yrow (η s) i R E₀)+
      G p (V0903ClockRemainderSpare.nrow (η s) i (deriv n s) R E₀)+
      G p (V0903ClockRemainderSpare.orow (η s) (deriv e s) p R E₀)) ∂OuterTableColumns.bracketMeasure L)≤
      ENNReal.ofReal (60*exp 2)*((∫⁻p,Ω p ∂OuterTableColumns.bracketMeasure L)+ENNReal.ofReal ((2:ℝ)^(-4*L)*S₀)):=by
  intro S ζ' η c e n f μ z R E₀ low G Ω iμ law tame obsK cap
  let :IsProbabilityMeasure μ:=iμ
  let m:=vol d (M D.p h)
  let :m.IsAddHaarMeasure:=by dsimp [m,vol];infer_instance
  have rg:=VisitAmbientGainPDE.raw_jets k₁ hk₁ pk₁ (c s)
  obtain ⟨_,df,pf⟩:=VisitFullArrayChart.positive_C2_density_of_chart m C hc hiC (raw k₁ (c s)) rg.1 rg.2
  have mom:ExponentialSquareMoment.HasMoment μ ∧ VisitPostChartFourthTransport.fourth μ f≠⊤:=by
    rw [law]; exact V0903ClockTameMoments.actual m f df tame
  have old:=VisitTerminalOriginalPhaseVectors.actual μ mom.1 f df pf mom.2 (fun _:X=>(0:ℝ)) (K:=0)
    (by simpa only [gradient_fun_const'] using (LipschitzWith.const (0:X):LipschitzWith 0 (fun _:X=>(0:X))))
  have cz:Continuous z:=(old.1 (ldir (η s))).1
  have iz:MemLp z 2 μ:=(old.1 (ldir (η s))).2.mono_exponent (by norm_num)
  have mass₀:mass (η s)≤1/128:=(V0903ClockPhysicalAxes.actual D.p1 ζ' i hs).2.2.2.2
  have eqz:=V0903ClockRemainderUnitZ.actual P (by norm_num : (0:ℝ)<1) (η s) mass₀ k₁ hk₁ pk₁ C hc hiC ps pt
  have rEq:R=V0903ClockRemainderPacking.pad ∘ (fun y=>matrix C (deriv c s) y (z y)):=by
    funext y;apply congrArg V0903ClockRemainderPacking.pad
    change (push C (full k₁ (c s) (deriv c s)) y).2-lift (deriv c s) (z y)=matrix C (deriv c s) y (z y)
    dsimp only [z]
    rw [eqz]
    exact V0903ClockRemainderJacobian.native C k₁ _ _ y
  have cr:Continuous R:=by
    rw [rEq]
    exact V0903ClockRemainderPacking.pad.continuous.comp
      ((V0903ClockRemainderJacobian.continuous_matrix C (hc.of_le (by norm_num)) hiC.continuous (deriv c s)).clm_apply cz)
  have ir:MemLp R 2 μ:=by
    rw [rEq]
    exact V0903ClockRemainderPacking.pad.comp_memLp'
      (V0903ClockRemainderJacobian.square_integrable μ C (hc.of_le (by norm_num)) hiC.continuous hl (deriv c s) z cz iz)
  let I:=Fin (VisitActualTraceSlots.physicalCount D.p h+VisitStackAuxiliaryFullLabels.size D.p h)
  let L₀:I→X→L[ℝ]VisitTerminalComplementLift.vec (Option (Fin (M D.p h))×Fin d):=
    fun i=>VisitTerminalComplementLift.lift (J:=Fin d) (init i)
  let B₀:=fun (i:I) (y:S)=>momentum f (init i) y-inner ℝ (init i) (e s) • z y
  have iB (i:I):MemLp (B₀ i) 2 μ:=
    ((old.1 (init i)).2.sub ((old.1 (ldir (η s))).2.const_smul (inner ℝ (init i) (e s)))).mono_exponent (by norm_num)
  have iE:MemLp E₀ 2 μ:=by
    change MemLp (fun y=>∑i:I,L₀ i (B₀ i y)) 2 μ
    have each (i:I):MemLp ((L₀ i) ∘ B₀ i) 2 μ:=(L₀ i).comp_memLp' (iB i)
    exact memLp_finsetSum Finset.univ (f:=fun i=>(L₀ i) ∘ B₀ i) (fun i _=>each i)
  have mE:Measurable E₀:=by
    change Measurable (fun y=>∑i:I,L₀ i (B₀ i y))
    exact Finset.measurable_fun_sum Finset.univ (f:=fun i=>(L₀ i) ∘ B₀ i) (fun i _=>
      (L₀ i).continuous.measurable.comp ((old.1 (init i)).1.sub (cz.const_smul (inner ℝ (init i) (e s)))).measurable)
  let a:=physicalCoeffs ζ' 1
  have lin:η=(fun t j=>t*a j):=funext (fun t=>funext (V0903ClockPhysicalAxes.linear ζ' t))
  have v:=V0903ClockPhysicalAxes.bill_deriv D.p1 ζ' i hs
  apply V0903ClockRemainderNativeBracket.actual μ η a lin (V0903ClockPhysicalAxes.mass_one D.p1 ζ')
    i hs R E₀ cr.measurable mE ir iE L S₀ hL hS Ω
  · intro p hp
    obtain ⟨dk,pk,lk⟩:=obsK p hp
    exact at_precision D eq Λ P hKL ζ hs hp.1 k₁ (k p) hk₁ pk₁ dk pk lk J hJ C₀ C h₀ hc hiC hl shear ps pt
      (V0903ClockPhysicalAxes.billVector ζ') (deriv c s) v.2 iμ law tame
  · exact cap

end
end ColdStartV13.V0903ClockRemainderPaid
#assert_standard_axioms ColdStartV13.V0903ClockRemainderPaid.at_precision

#assert_standard_axioms ColdStartV13.V0903ClockRemainderPaid.integrated

