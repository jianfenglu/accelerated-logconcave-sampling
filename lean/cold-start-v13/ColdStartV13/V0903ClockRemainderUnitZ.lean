import ColdStartV13.VisitStackAuxiliaryTerminalLDIR
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.StandardAxiomAudit

/-! The LDIR mark in the actual old-row projection is exactly the
input likelihood gradient appearing in the chart's physical velocity.
The auxiliary reference derivatives cancel on the untouched spare. -/
namespace ColdStartV13.V0903ClockRemainderUnitZ
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State vol)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitTerminalPaddedFrame (rho ldir rho_price)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
open ColdStartV13.VisitNativeTranslatedReference (ref reference_density)
open ColdStartV13.VisitChartContinuity (obs)
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open scoped RealInnerProductSpace
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)

theorem actual (P:Measure X)[IsProbabilityMeasure P]{r:ℝ}(hr:0<r)
    (η:Fin n→ℝ)(hη:∑i,(η i)^2≤1/128)
    (k:Joint X→ℝ)(hk:ContDiff ℝ 2 k)(hp:∀z,0<k z)
    (C:S≃S)(hC:ContDiff ℝ 3 C)(hi:ContDiff ℝ 3 C.symm)
    (hs:∀y,peek (Fin.last n) (C y)=peek (Fin.last n) y)
    (ht:∀y w,C (y+atom (Fin.last n) w)=C y+atom (Fin.last n) w):
    let e:=spareCompletion η
    let f:=obs C (raw k e)
    momentum f (ldir η)=fun y=>VisitGainNativeSpare.momentum k e (C.symm y):=by
  intro e f
  let D:A→L[ℝ]X:=0
  let R:=ref P r D
  let j:=Fin.last n
  let m:=vol d (n+1)
  let :m.IsAddHaarMeasure:=by dsimp [m,vol];infer_instance
  have hraw:=raw_jets k hk hp e
  have hf:=VisitFullArrayChart.positive_C2_density_of_chart m C hC hi _ hraw.1 hraw.2
  have hR:=reference_density P hr D
  have df:Differentiable ℝ (Real.log ∘ f):=
    (hf.2.1.log (fun z=>(hf.2.2 z).ne')).differentiable (by norm_num)
  have dr:Differentiable ℝ (Real.log ∘ R):=
    (hR.2.1.log (fun z=>(hR.2.2 z).ne')).differentiable (by norm_num)
  have eq:(fun z=>Real.log (f z/R z))=(Real.log ∘ f)-(Real.log ∘ R):=
    funext (fun z=>Real.log_div (hf.2.2 z).ne' (hR.2.2 z).ne')
  funext y
  apply ext_inner_right ℝ
  intro q
  rw [VisitStackAuxiliaryTerminalLDIR.actual]
  have hh:=VisitGainNativeSpare.score P hr D k hk hp e C hC hi j (fun _=>rfl) hs ht (C.symm y) q
  change fderiv ℝ (fun z=>Real.log (f z/R z)) (C (C.symm y)) (atom j q)=
    e j*inner ℝ (VisitGainNativeSpare.momentum k e (C.symm y)) q at hh
  rw [C.apply_symm_apply,eq,fderiv_sub (df y) (dr y),_root_.sub_apply,
    VisitGainNativeSpare.ref_spare P hr D j (fun _=>rfl)] at hh
  change (rho η)⁻¹*(fderiv ℝ (Real.log ∘ f) y (atom j q)+inner ℝ (peek j y) q)=_
  have h:e j=rho η:=rfl
  rw [h,sub_neg_eq_add] at hh
  rw [hh,←mul_assoc,inv_mul_cancel₀ (rho_price η hη).1.ne',one_mul]

end
end ColdStartV13.V0903ClockRemainderUnitZ
#assert_standard_axioms ColdStartV13.V0903ClockRemainderUnitZ.actual
