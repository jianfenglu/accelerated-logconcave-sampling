import ColdStartV13.V0903ClockPhysicalUpperLaw
import ColdStartV13.V0903ClockRemainderOmega
import ColdStartV13.V0903QuantitativeSecondPrice
import ColdStartV13.V0903ClockShearBracket

/-! All positive precisions at any physical length on the original
completed path, including its unsampled endpoint. The two Borel
conditional costs used in the shifted score/KL bound are paid by
the same all-node native coupon; the last Gaussian is the original
spare, not an independent replacement for the selected bank. -/
namespace ColdStartV13.V0903ClockShearOmega
open Set Real MeasureTheory ProbabilityTheory
open VisitArrayConditioning (Space ArraySpace)
open VisitNativeAncestralDensity (State vol)
open VisitNativeTraceRead (peek atom)
open VisitTerminalOriginalPhaseVectors (position momentum)
open VisitTerminalCalibratedDirect (hi)
open VisitTerminalProjectedLaw (cost)
open VisitTerminalActualUpperLaw (pack unpack equiv)
open VisitTerminalPaddedFrame (ncol)
open VisitStackAuxiliaryColumnIdentity (physicalCoeffs physical_mass)
open VisitCoefficientPhysicalPath (mass retained_mass)
open VisitSubarrayCoordinates (spareCompletion)
open VisitStackAuxiliaryBPObservedMarks (U)
open VisitStackAuxiliaryFixedLengthColumn (column)
open VisitStackAuxiliaryFixedLengthObservedLaw (wide take)
open VisitStackAuxiliaryBPNativeShear (shearAmbient)
open VisitStackAuxiliaryFullLabels (M)
open VisitJointPhaseWhite (Joint)
open VisitObservedPhaseWhite (momentumObservedLaw)
open VisitAmbientGainPDE (raw)
open VisitChartContinuity (obs)
open VisitSparePhysical (precisionGain)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction)
open ExponentialSquareMoment (HasMoment)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal Gradient
noncomputable section
variable {d h:ℕ}
local notation "X" => Space d
local notation "γ" => stdGaussian X

set_option maxHeartbeats 800000 in
theorem upper (D:Data d)(eq:D.H=h+1)(Λ:Measure (X×X))[IsProbabilityMeasure Λ](ζ:Reduction D.p D.H)
    {s p:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(hp:10≤p)
    (C₀ C:State d (M D.p h)≃State d (M D.p h))(cc:ContDiff ℝ 3 C)(ic:ContDiff ℝ 3 C.symm)
    (ps:∀x,peek (Fin.last _) (C x)=peek (Fin.last _) x)
    (pt:∀x w,C (x+atom (Fin.last _) w)=C x+atom (Fin.last _) w)
    (shear:⇑C=shearAmbient (p:=D.p) (h:=h) (1/2) ∘ ⇑C₀)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(pk:∀z,0<k z)
    (lk:(momentumObservedLaw Λ (precisionGain p) (sqrt (1-(precisionGain p)^2))).map (WithLp.toLp 2)=
      densityLaw (stdGaussian (Joint X)) k)
    (J:X→ℝ)(dj:ContDiff ℝ 2 J){K:NNReal}(lj:LipschitzWith K (gradient J))
    (f:State d (M D.p h)→ℝ)(cf:ContDiff ℝ 2 f)(pf:∀y,0<f y)
    (i:Fin (VisitActualTraceSlots.physicalCount D.p h+VisitStackAuxiliaryFullLabels.size D.p h))
    (v:Fin (M D.p h)→ℝ):
    let S:=State d (M D.p h)
    let η:=physicalCoeffs (eq ▸ ζ:Reduction D.p (h+1)) s
    let μ:=(V0903TimeOriginalFamily.fill Λ (spareCompletion η)).map C
    let H:=hi (fun y:S=>y.1) (fun y j=>peek j.castSucc y) (peek (Fin.last _)) η p
    let R:=fun y:S=>momentum f (ncol η i) y-(1/2:ℝ) • position f J y
    let Ω:=V0903QuantitativeOmega.native D eq Λ ζ C₀ C J k s p v
    IsProbabilityMeasure μ → HasMoment μ → μ=densityLaw (vol d (M D.p h)) f →
    VisitPostChartFourthTransport.fourth μ f≠⊤ →
    ENNReal.ofReal (cost (μ.prod γ) H (position f J ∘ Prod.fst))≤Ω ∧
    ENNReal.ofReal (1/2)*ENNReal.ofReal (cost (μ.prod γ) H (R ∘ Prod.fst))≤Ω:=by
  intro S η μ _H _R Ω pr hm lf h4
  let :IsProbabilityMeasure μ:=pr
  let ζ':Reduction D.p (h+1):=eq ▸ ζ
  let n:=VisitActualTraceSlots.physicalCount D.p h+VisitStackAuxiliaryFullLabels.size D.p h
  let b:=column ζ' s p
  let g:=obs C (raw k b)
  let ν:=densityLaw (vol d (M D.p h)) g
  let A:=fun y:S=>U (g ∘ unpack) J (pack y)
  let E:=V0903QuantitativeArray.E g J k p b C
  let F:=fun y:S=>ENNReal.ofReal (‖A y‖^2+‖E y‖^2)
  have massb:mass η≤1/128:=by
    change mass (physicalCoeffs ζ' s)≤_
    rw [physical_mass]
    exact (retained_mass D.p1 ζ' s).trans (by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2),hs.1,hs.2])
  have high:=(V0903ClockPhysicalUpperLaw.actual Λ D.p1 ζ eq hs hp k hk pk lk C cc ic ps pt)
  have bu:=V0903QuantitativeSecondPrice.bundle μ hm f cf pf lf h4 J dj lj η i massb hp k hk pk C cc ic ps pt high
  have den:=VisitStackAuxiliaryFixedLengthDensity.actual Λ D.p1 ζ eq hs hp k hk pk lk C cc ic
  have cg:ContDiff ℝ 2 g:=den.2.1
  have pg:∀z,0<g z:=den.2.2
  have cm:=VisitStackAuxiliaryFixedLengthNativeMark.continuous_mark p b C ic.continuous k hk pk
  have ma:Continuous (V0903QuantitativeResidual.array : (X×ArraySpace (n+1) d→L[ℝ]ℝ)→ArraySpace (n+1) d):=by
    unfold V0903QuantitativeResidual.array;fun_prop
  have me:Measurable E:=(ma.measurable.comp (measurable_fderiv ℝ _)).sub
    ((VisitArrayConditioning.lift _).continuous.comp cm).measurable
  have mA:Measurable A:=(VisitStackAuxiliaryBPObservedMarks.U_continuous _ (cg.comp (equiv d n).symm.contDiff)
    (fun _=>pg _) J dj).measurable.comp (equiv d n).continuous.measurable
  have mf:Measurable F:=((mA.norm.pow_const 2).add (me.norm.pow_const 2)).ennreal_ofReal
  have h:(∫⁻y,F y ∂ν)≤Ω:=by
    have e:=V0903ClockRemainderOmega.payoff Λ D.p1 ζ eq hs hp k hk pk lk C cc ic F mf
    refine e.le.trans ?_
    apply lintegral_mono
    intro w
    change F (C (take eq w)) ≤ _
    have pos(x:S):C x=shearAmbient (p:=D.p) (h:=h) (1/2) (C₀ x):=congrFun shear x
    rw [pos (take eq w)]
    exact le_add_of_nonneg_right bot_le
  exact ⟨bu.2.1.trans h,bu.1.trans h⟩
end
end ColdStartV13.V0903ClockShearOmega
#assert_standard_axioms ColdStartV13.V0903ClockShearOmega.upper

#print axioms ColdStartV13.V0903ClockShearOmega.upper
