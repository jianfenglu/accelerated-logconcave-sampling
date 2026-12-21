import ColdStartV13.V0903ClockRemainderTransport
import ColdStartV13.V0903ClockRemainderUnitZ
import ColdStartV13.VisitStackAuxiliaryBPZCE
import ColdStartV13.V0903ClockProjectedEnergy
import ColdStartV13.V0903ClockRemainderNativeBill

/-! Finite-precision CE of the *actual pushed physical clock drift*
minus the explicit dη z₁ term, not a hypothesized input-score identity.
The unit and finite-precision likelihoods are distinct: the latter is
selected at the actual p and is held together only by the observed law. -/
namespace ColdStartV13.V0903ClockRemainderActualTransport
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace lift)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitTerminalActualUpperLaw (pack unpack equiv)
open ColdStartV13.VisitTerminalCalibratedDirect (hi)
open ColdStartV13.VisitTerminalPaddedFrame (rho ldir)
open ColdStartV13.VisitSparePhysical (precisionGain spareGain observedColumn)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw full raw_jets)
open ColdStartV13.VisitChartDivergence (push)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.V0903ClockRemainderJacobian (matrix native)
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "γ" => stdGaussian X

set_option maxHeartbeats 750000 in
theorem actual (P:Measure X)[IsProbabilityMeasure P]{r:ℝ}(hr:0<r)
    (η:Fin n→ℝ)(hm:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k₁ k:Joint X→ℝ)(hk₁:ContDiff ℝ 2 k₁)(pk₁:∀z,0<k₁ z)
    (hk:ContDiff ℝ 2 k)(pk:∀z,0<k z)
    (C:S≃S)(hc:ContDiff ℝ 3 C)(hiC:ContDiff ℝ 3 C.symm)
    (hs:∀y,peek (Fin.last n) (C y)=peek (Fin.last n) y)
    (ht:∀y w,C (y+atom (Fin.last n) w)=C y+atom (Fin.last n) w)
    (μ:Measure S)[IsProbabilityMeasure μ](v u:Fin (n+1)→ℝ)(hu:∀i,i≠Fin.last n→u i=v i):
    let e:=spareCompletion η
    let _σ:=spareGain e (Fin.last n) (precisionGain p)
    let b:=observedColumn e (Fin.last n) (precisionGain p)
    let f:=obs C (raw k₁ e)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (n+1)) g
    let O:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last n)) η p
    let Z:=momentum f (ldir η)
    let R:=fun y=>(push C (full k₁ e v) y).2-lift v (Z y)
    μ=densityLaw (vol d (n+1)) f → (μ.prod γ).map O=ν.map pack →
    Continuous Z → Integrable Z μ → Integrable R μ →
    Integrable (observedMark k p b C) ν → Integrable (peek (Fin.last n)) ν →
    (μ.prod γ)[R ∘ Prod.fst|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ]
      fun z=>matrix C u (unpack (O z)) (observedMark k p b C (unpack (O z))):=by
  intro e σ b f g ν O Z R hμ law cZ iZ iR iW iS
  let m:=vol d (n+1)
  let :m.IsAddHaarMeasure:=by dsimp [m,vol];infer_instance
  have hrw:=raw_jets k₁ hk₁ pk₁ e
  have hf:=VisitFullArrayChart.positive_C2_density_of_chart m C hc hiC _ hrw.1 hrw.2
  have hZ:=VisitStackAuxiliaryBPZCE.actual P hr η hp k hk pk C hc hiC hs ht μ f
    hf.2.1 hf.2.2 hμ hm law cZ iZ iW iS
  have zid:Z=fun y=>VisitGainNativeSpare.momentum k₁ e (C.symm y):=
    V0903ClockRemainderUnitZ.actual P hr η hm k₁ hk₁ pk₁ C hc hiC hs ht
  have eR:R=(fun y=>matrix C v y (Z y)):=by
    funext y
    change (push C (full k₁ e v) y).2-lift v (Z y)=matrix C v y (Z y)
    rw [zid];exact native C k₁ e v y
  rw [eR] at iR ⊢
  exact V0903ClockRemainderTransport.actual μ C (hc.of_le (by norm_num)) hiC.continuous ht v u hu
    σ (Real.sqrt (1-σ^2)) Z (observedMark k p b C) iZ iR hZ

set_option maxHeartbeats 750000 in
/-- Exact squared cost of the actual projected clock transport: it equals
the pre-shear whole-tree W coupon, with compatible off-spare tangent, at
the identical raw position and likelihood. No conditional score is assumed. -/
theorem upper (P:Measure X)[IsProbabilityMeasure P]{r:ℝ}(hr:0<r)
    (η:Fin n→ℝ)(hm:∑i,(η i)^2≤1/128){p:ℝ}(hp:10≤p)
    (k₁ k:Joint X→ℝ)(hk₁:ContDiff ℝ 2 k₁)(pk₁:∀z,0<k₁ z)
    (hk:ContDiff ℝ 2 k)(pk:∀z,0<k z)
    (C:S≃S)(hc:ContDiff ℝ 3 C)(hiC:ContDiff ℝ 3 C.symm)
    (hs:∀y,peek (Fin.last n) (C y)=peek (Fin.last n) y)
    (ht:∀y w,C (y+atom (Fin.last n) w)=C y+atom (Fin.last n) w)
    (C₀:S≃S)(h₀:Differentiable ℝ C₀)(same:∀x,(C x).2=(C₀ x).2)
    {L:NNReal}(hl:LipschitzWith L C)
    (μ:Measure S)[IsProbabilityMeasure μ](v u:Fin (n+1)→ℝ)(hu:∀i,i≠Fin.last n→u i=v i):
    let e:=spareCompletion η
    let _σ:=spareGain e (Fin.last n) (precisionGain p)
    let b:=observedColumn e (Fin.last n) (precisionGain p)
    let f:=obs C (raw k₁ e)
    let g:=obs C (raw k b)
    let ν:=densityLaw (vol d (n+1)) g
    let O:=hi (fun y:S=>y.1) (fun y i=>peek i.castSucc y) (peek (Fin.last n)) η p
    let Z:=momentum f (ldir η)
    let R:=fun y=>(push C (full k₁ e v) y).2-lift v (Z y)
    μ=densityLaw (vol d (n+1)) f → (μ.prod γ).map O=ν.map pack →
    Continuous Z → MemLp Z 2 μ →
    Measurable (observedMark k p b C) → Integrable (observedMark k p b C) ν →
    Integrable (peek (Fin.last n)) ν →
    ENNReal.ofReal (VisitTerminalProjectedLaw.cost (μ.prod γ) O (R ∘ Prod.fst))=
      ∫⁻ y,VisitStackAuxiliaryFixedLengthOmegaWPhysical.cost C₀ u b k p (C₀ (C.symm y)) ∂ν:=by
  intro e σ b f g ν O Z R hμ law cZ hZ mW iW iS
  let em:S≃ᵐVisitTerminalActualUpperLaw.Block d n:=(equiv d n).toHomeomorph.toMeasurableEquiv
  let W:=fun y=>matrix C u y (observedMark k p b C y)
  have hiW:Measurable W:=((continuous_fst.clm_apply continuous_snd :
      Continuous (fun z:(X→L[ℝ]A)×X=>z.1 z.2))).measurable.comp
    ((V0903ClockRemainderJacobian.continuous_matrix C (hc.of_le (by norm_num)) hiC.continuous u).measurable.prodMk mW)
  have mo:Measurable O:=by unfold O hi;fun_prop
  have zid:Z=fun y=>VisitGainNativeSpare.momentum k₁ e (C.symm y):=
    V0903ClockRemainderUnitZ.actual P hr η hm k₁ hk₁ pk₁ C hc hiC hs ht
  have rEq:R=fun y=>matrix C v y (Z y):=by
    funext y
    change (push C (full k₁ e v) y).2-lift v (Z y)=matrix C v y (Z y)
    rw [zid];exact native C k₁ e v y
  have iR:MemLp R 2 μ:=rEq.symm ▸ V0903ClockRemainderJacobian.square_integrable μ C (hc.of_le (by norm_num))
    hiC.continuous hl v Z cZ hZ
  have he:=actual P hr η hm hp k₁ k hk₁ pk₁ hk pk C hc hiC hs ht μ v u hu hμ law cZ
    (hZ.integrable (by norm_num)) (iR.integrable (by norm_num)) iW iS
  have hE:=V0903ClockProjectedEnergy.actual (μ.prod γ) ν O mo em (R ∘ Prod.fst) (iR.comp_fst γ) W hiW law he
  rw [hE]
  apply lintegral_congr
  intro y
  change ENNReal.ofReal (‖matrix C u y (observedMark k p b C y)‖^2)=_
  rw [V0903ClockRemainderNativeBill.cost_eq]
  simpa only [C.apply_symm_apply] using V0903ClockRemainderNativeBill.unchanged C C₀
    (hc.differentiable (by norm_num)) h₀ same u b k p (C.symm y)

end
end ColdStartV13.V0903ClockRemainderActualTransport
#assert_standard_axioms ColdStartV13.V0903ClockRemainderActualTransport.actual
#assert_standard_axioms ColdStartV13.V0903ClockRemainderActualTransport.upper
