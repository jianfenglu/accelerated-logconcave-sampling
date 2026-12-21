import ColdStartV13.VisitStackAuxiliaryBPSpareProjection
import ColdStartV13.VisitGainNativeSpare
import ColdStartV13.VisitActualNativeMomentumEnergy
import ColdStartV13.VisitActualPhaseMomentumL2

namespace ColdStartV13.VisitStackAuxiliaryBPUpperZScore
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalUpperPhysicalMarks
open ColdStartV13.VisitTerminalPaddedFrame (rho)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitNativeTranslatedReference ColdStartV13.VisitChartContinuity
open ColdStartV13.VisitAmbientGainPDE (raw raw_jets)
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualPhaseMomentumL2
open scoped RealInnerProductSpace Gradient
noncomputable section
set_option maxHeartbeats 1200000
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "Y" => X×(Fin n→X)
local notation "B" => Block d n

theorem unpack_spare (v : X) :
    unpack ((0:Y),v)=atom (Fin.last n) v := by
  refine Prod.ext (by change (0:X)=0; rfl) ?_
  apply PiLp.ext
  intro ij
  rcases ij with ⟨i,j⟩
  change Fin.snoc (α:=fun _=>X) (fun _ : Fin n=>0) v i j=
    basis (Fin.last n) i * v j
  induction i using Fin.lastCases with
  | last => simp [basis]
  | cast i => simp [basis,Fin.castSucc_ne_last]

/-- Exact normalized upper score on the literal packed spare. The factor
rho*σ from the retained native column cancels the prescribed upper
normalizer, leaving the already paid unscaled observedMark. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (η : Fin n→ℝ) {p : ℝ} (_hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (C : S≃S) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hS : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (hT : ∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w) :
    let β := precisionGain p
    let e := spareCompletion η
    let σ := spareGain e (Fin.last n) β
    let b := observedColumn e (Fin.last n) β
    let Q := obs C (raw k b) ∘ unpack
    (rho η*σ)≠0 → ∀(y : B) (v : X),
    VisitTerminalUpperPhysicalMarks.z Q (rho η*σ) v y=
      ⟪observedMark k p b C (unpack y),v⟫_ℝ := by
  intro β e σ b Q hR y v
  let j := Fin.last n
  let x := (equiv d n).symm y
  let D : A→L[ℝ]X := 0
  let H := obs C (raw k b)
  let Ref := ref P r D
  have Hraw := raw_jets k hk hkP b
  let m := vol d (n+1)
  let : m.IsAddHaarMeasure := by dsimp [m,vol]; infer_instance
  have Hobs := VisitFullArrayChart.positive_C2_density_of_chart m C hC hI _ Hraw.1 Hraw.2
  have href := reference_density P hr D
  have hObs : Differentiable ℝ (Real.log ∘ H) :=
    (Hobs.2.1.log (fun y=>(Hobs.2.2 y).ne')).differentiable (by norm_num)
  have hRef : Differentiable ℝ (Real.log ∘ Ref) :=
    (href.2.1.log (fun y=>(href.2.2 y).ne')).differentiable (by norm_num)
  have hQ : fderiv ℝ (Real.log ∘ Q) y (0,v)=fderiv ℝ (Real.log ∘ H) x (atom j v) := by
    change fderiv ℝ ((Real.log ∘ H) ∘ (equiv d n).symm) y (0,v)=_
    rw [fderiv_comp y (hObs x) (equiv d n).symm.differentiableAt,
      ContinuousLinearEquiv.fderiv,ContinuousLinearMap.comp_apply]
    change fderiv ℝ (Real.log ∘ H) x (unpack ((0:Y),v))=
      fderiv ℝ (Real.log ∘ H) x (atom (Fin.last n) v)
    rw [unpack_spare]
  have hx : peek j x=y.2 := congrArg Prod.snd ((equiv d n).apply_symm_apply y)
  have hRatio : (fun q=>Real.log (H q/Ref q))=(Real.log ∘ H)-(Real.log ∘ Ref) :=
    funext (fun q=>Real.log_div (Hobs.2.2 q).ne' (href.2.2 q).ne')
  have h := VisitGainNativeSpare.score P hr D k hk hkP b C hC hI j (fun _=>rfl) hS hT (C.symm x) v
  change fderiv ℝ (fun q=>Real.log (H q/Ref q)) (C (C.symm x)) (atom j v)=
    b j*⟪VisitGainNativeSpare.momentum k b (C.symm x),v⟫_ℝ at h
  rw [C.apply_symm_apply,hRatio,fderiv_sub (hObs x) (hRef x),_root_.sub_apply,
    VisitGainNativeSpare.ref_spare P hr D j (fun _=>rfl) x v,hx] at h
  have hb : b j=(rho η*σ)/β := by
    unfold b observedColumn scaledSpare
    rw [ite_eq_left rfl]
    change σ*rho η / β=_
    rw [mul_comm]
  have hm : observedMark k p b C x=β⁻¹ • VisitGainNativeSpare.momentum k b (C.symm x) := by
    simp only [observedMark,score,rawRead,VisitGainNativeSpare.momentum,gradient,map_smul,β]
  change (rho η*σ)⁻¹*(fderiv ℝ (Real.log ∘ Q) y (0,v)+⟪y.2,v⟫_ℝ)=
    ⟪observedMark k p b C x,v⟫_ℝ
  have hs : fderiv ℝ (Real.log ∘ H) x (atom j v)+⟪y.2,v⟫_ℝ=
      b j*⟪VisitGainNativeSpare.momentum k b (C.symm x),v⟫_ℝ := by linarith only [h]
  rw [hQ,hs,hb,hm,real_inner_smul_left]
  rw [←mul_assoc,div_eq_mul_inv,←mul_assoc,inv_mul_cancel₀ hR,one_mul]
end
end ColdStartV13.VisitStackAuxiliaryBPUpperZScore
#print axioms ColdStartV13.VisitStackAuxiliaryBPUpperZScore.actual
