import ColdStartV13.V0808DirectNativeLeadingExact
import ColdStartV13.V0808InitialHeldScheduledCEFace
import ColdStartV13.V0808InitialHEBRootProduct
import ColdStartV13.VisitControllerWindowFTC
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Bracket average of the literal signed root curvature. The positive
tape certificate is used only to prove equality with the written row;
the scalar leading derivative is the actual real Hessian pairing. -/
namespace ColdStartV13.V0808TimeOriginalLeadingMean
open Set Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal Interval ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.VisitLengthDensity (law)
open ColdStartV13.VisitInitialLengthAvPrimitive (length_support)
open ColdStartV13.VisitPathComparisonScalar (timeAvg)
open ColdStartV13.VisitControllerWindowFTC (onPair Window)
open ColdStartV13.VisitTerminalCharts (clip clip_eq)
open ColdStartV13.VisitInitialOutputMarkedEnergy (B)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.V0808InitialHEBRootStarTable (V)
open ColdStartV13.V0808InitialHEBRootProduct (zeroLocal)
open ColdStartV13.V0808InitialHeldScheduledCEFace (Inputs)
open ColdStartV13.V0808DirectNativeKernel (Param β e)
open ColdStartV13.V0808DirectNativeWindow (Tape)
open ColdStartV13.V0808DirectNativeProject (native window)
open ColdStartV13.V0808DirectLeadingReadFields (cost reads)
open ColdStartV13.V0808DirectLeadingWindow (raw written)
open ColdStartV13.V0808DirectNativeLeadingExact (signed)
open ColdStartV13.ScheduledComparisonLaw (phaseLaw phaseLaw_hasMoment)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "Q" => (ℝ×ℝ)×ℝ
local notation "I" => Icc (0:ℝ) (1/2)

def curvature (C : Data d) (Λ : Measure (X×X)) [IsProbabilityMeasure Λ]
    (ζ : Reduction C.p C.H) (a : Tape C) : ℝ :=
  let t := clip (1/2) a.1.1
  let q := reads C Λ ζ a
  fderiv ℝ (fderiv ℝ (V C t)) (q.1+t • B C.frame t q.1 q.2.1) q.2.2 q.2.2

abbrev old (D : Inputs d) := phaseLaw D.C.frame D.depth D.ξ D.hist (D.step+1)

def leading (D : Inputs d) : Q→ℝ :=
  letI : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ := zeroLocal D.C.p D.C.H
  native D.C (old D) ζ (signed D.C (old D) ζ)

def K (D : Inputs d) (t s : ℝ) : ℝ :=
  letI : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ := zeroLocal D.C.p D.C.H
  ∫ p,native D.C (old D) ζ (curvature D.C (old D) ζ) ((t,s),p) ∂bracketMeasure D.C.L

def weighted (D : Inputs d) (t s : ℝ) : ℝ :=
  ∫ p,leading D ((t,s),p) ∂bracketMeasure D.C.L

theorem weighted_eq (D : Inputs d) {s : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (t : ℝ) :
    weighted D t s=s*K D t s := by
  let : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ := zeroLocal D.C.p D.C.H
  have h (p : ℝ) : leading D ((t,s),p)=
      s*native D.C (old D) ζ (curvature D.C (old D) ζ) ((t,s),p) := by
    change native D.C (old D) ζ (signed D.C (old D) ζ) ((t,s),p)=
      s*native D.C (old D) ζ (curvature D.C (old D) ζ) ((t,s),p)
    unfold native
    simp only [signed,curvature,V0808DirectNativeKernel.s,clip_eq hs,integral_const_mul]
  change (∫ p,leading D ((t,s),p) ∂bracketMeasure D.C.L)=
    s*(∫ p,native D.C (old D) ζ (curvature D.C (old D) ζ) ((t,s),p) ∂bracketMeasure D.C.L)
  simp_rw [h,integral_const_mul]

theorem weight_nonneg (D : Inputs d) (u : D.C.ClockChoice) (t s : ℝ) :
    0≤weighted D t s := by
  let : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let ζ := zeroLocal D.C.p D.C.H
  have h (a : Tape D.C) : 0≤signed D.C (old D) ζ a := by
    rw [←V0808DirectNativeLeadingExact.fidelity D.C u (old D) ζ]
    exact ENNReal.toReal_nonneg
  unfold weighted leading native
  exact integral_nonneg (fun _=>integral_nonneg (fun _=>integral_nonneg (fun _=>h _)))

set_option maxHeartbeats 1400000 in
/-- Exact, not a one-sided comparison: written B_* is the real integral
of the native signed curvature contracted on its original tape. -/
theorem tape (C : Data d) (step : ℕ) (u : C.ClockChoice) (Λ : Measure (X×X))
    [IsProbabilityMeasure Λ] (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv Λ (ν.prod (stdGaussian X))≠⊤) (ζ : Reduction C.p C.H) :
    let J := native C Λ ζ (signed C Λ ζ)
    Integrable J (window C step) ∧
    (∫ z,J z ∂window C step)=(written C step u Λ ζ).toReal := by
  intro J
  let T := (volume : Measure ℝ).restrict I
  let σ := law d step
  let π := bracketMeasure (C.L:ℝ)
  let μ := window C step
  let : IsFiniteMeasure T := ⟨by
    unfold T; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let : SFinite π := by unfold π bracketMeasure; infer_instance
  let : SFinite μ := by change SFinite ((T.prod σ).prod π); infer_instance
  let Y := ArraySpace (Total C.p C.H+1) d
  let p : Q×X→Param d := fun q=>((q.1.1.2,q.2),q.1.2)
  have mp : Measurable p := (measurable_fst.fst.snd.prodMk measurable_snd).prodMk measurable_fst.snd
  let A : Q×X→ℝ×Param d := fun q=>(q.1.1.1,p q)
  have mA : Measurable A := measurable_fst.fst.fst.prodMk mp
  obtain ⟨L,hL,hLaw⟩ := V0808DirectNativeKernel.actual C Λ ζ
  let : IsMarkovKernel L := hL
  let R : Kernel (Q×X) Y := L.comap p mp
  have hR (q : Q×X) : R q=
      (sourceRetainedJoint (Λ.condKernel q.2) (axis (β (p q)) (e C ζ (p q))) (β (p q))).fst := by
    rw [show R q=L (p q) from Kernel.comap_apply _ _ _]
    exact hLaw (p q)
  let P := μ.prod Λ.fst
  let N := P ⊗ₘ R
  let c : (Q×X)×Y→ℝ≥0∞ := fun q=>cost C Λ ζ (A q.1,q.2)
  have mc : Measurable c := (V0808DirectLeadingReadFields.cost_meas C Λ ζ).comp
    ((mA.comp measurable_fst).prodMk measurable_snd)
  let G : Q×X→ℝ≥0∞ := fun q=>∫⁻ y,c (q,y) ∂R q
  have mG : Measurable G := mc.lintegral_kernel_prod_right'
  have hmass : (∫⁻ q,c q ∂N)=written C step u Λ ζ := by
    rw [show N=P ⊗ₘ R from rfl,Measure.lintegral_compProd mc]
    change (∫⁻ q,G q ∂μ.prod Λ.fst)=_
    rw [lintegral_prod _ mG.aemeasurable]
    change (∫⁻ z,∫⁻ x,G (z,x) ∂Λ.fst ∂(T.prod σ).prod π)=_
    rw [lintegral_prod _ mG.lintegral_prod_right'.aemeasurable,
      lintegral_prod _ mG.lintegral_prod_right'.lintegral_prod_right'.aemeasurable,
      ←(V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ).1]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet I)] with t ht
    apply lintegral_congr_ae
    filter_upwards [length_support d step] with s hs
    let H : ℝ→X→ℝ≥0∞ := fun p x=>G (((t,s),p),x)
    have mH : Measurable (Function.uncurry H) :=
      mG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hSwap := lintegral_lintegral_swap (μ:=π) (ν:=Λ.fst) (f:=H) mH.aemeasurable
    change (∫⁻ p,∫⁻ x,H p x ∂Λ.fst ∂π)=raw C Λ ζ t s
    rw [hSwap,←V0808DirectLeadingRawId.rawId C Λ ζ ht hs]
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro w
    change (∫⁻ y,c ((((t,s),w),x),y) ∂R (((t,s),w),x))=_
    rw [hR (((t,s),w),x)]
  let f : (Q×X)×Y→ℝ := fun q=>(c q).toReal
  obtain ⟨hf,hfEq⟩ := V0808DirectPositiveRealMass.actual N c mc
    (fun q=>V0808DirectLeadingReadFields.cost_finite C Λ ζ (A q.1,q.2)) hmass
    (V0808DirectLeadingWindow.actual C step u Λ ν hKL ζ).2
  have hfv : (∫ q,f q ∂N)=(written C step u Λ ζ).toReal := by
    simpa only [abs_of_nonneg ENNReal.toReal_nonneg] using hfEq
  let U : Q×X→ℝ := fun q=>∫ y,f (q,y) ∂R q
  have hU : Integrable U (μ.prod Λ.fst) := hf.integral_compProd
  have hEq (z : Q) : J z=∫ x,U (z,x) ∂Λ.fst := by
    unfold J native
    apply integral_congr_ae
    refine ae_of_all _ (fun x=>?_ )
    let q : Param d := p (z,x)
    change (∫ y,signed C Λ ζ (A (z,x),y)
      ∂(sourceRetainedJoint (Λ.condKernel x) (axis (β q) (e C ζ q)) (β q)).fst)=
        ∫ y,f ((z,x),y) ∂R (z,x)
    rw [hR (z,x)]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>(V0808DirectNativeLeadingExact.fidelity C u Λ ζ (A (z,x),y)).symm)
  refine ⟨hU.integral_prod_left.congr (ae_of_all _ (fun z=>(hEq z).symm)),?_⟩
  simp_rw [hEq]
  rw [←integral_prod _ hU,←Measure.integral_compProd hf]
  exact hfv

theorem actual (D : Inputs d) (u : D.C.ClockChoice) (ν : Measure X) [IsProbabilityMeasure ν]
    (hKL : klDiv (old D) (ν.prod (stdGaussian X))≠⊤) :
    letI : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
    let ζ := zeroLocal D.C.p D.C.H
    Integrable (leading D) (window D.C D.step) ∧
      Integrable (onPair (fun t s=>s*K D t s)) (Window (law d D.step) (1/2)) ∧
      (∀ᵐ s ∂law d D.step,∀ t∈I,0≤s*K D t s) ∧
      timeAvg (law d D.step) (1/2) (fun t s=>s*K D t s)=(written D.C D.step u (old D) ζ).toReal := by
  intro ζ
  let : IsProbabilityMeasure (old D) := (phaseLaw_hasMoment D.C.frame D.depth D.ξ D.hist (D.step+1)).1
  let τ := (volume : Measure ℝ).restrict I
  let σ := law d D.step
  let π := bracketMeasure (D.C.L:ℝ)
  let : IsFiniteMeasure τ := ⟨by
    unfold τ; rw [Measure.restrict_apply_univ,Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let : SFinite π := by unfold π bracketMeasure; infer_instance
  obtain ⟨hJ,hB⟩ := tape D.C D.step u (old D) ν hKL ζ
  have hL : Integrable (leading D) ((τ.prod σ).prod π) := hJ
  have hW : Integrable (fun q : ℝ×ℝ=>weighted D q.1 q.2) (τ.prod σ) := hL.integral_prod_left
  have hW' : Integrable (onPair (weighted D)) (σ.prod τ) := hW.swap
  have hEq : onPair (weighted D)=ᵐ[σ.prod τ] onPair (fun t s=>s*K D t s) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ:=σ) (ν:=τ)).ae (length_support d D.step)]
      with z hz
    exact weighted_eq D hz z.2
  have hPos : ∀ᵐ s ∂σ,∀t∈I,0≤s*K D t s := by
    filter_upwards [length_support d D.step] with s hs
    exact fun t _=> (weighted_eq D hs t) ▸ weight_nonneg D u t s
  refine ⟨hL,?_,hPos,?_⟩
  · unfold Window
    rw [restrict_Ioc_eq_restrict_Icc]
    exact hW'.congr hEq
  · unfold timeAvg
    simp_rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
      restrict_Ioc_eq_restrict_Icc]
    change (∫ s,∫ t,onPair (fun t s=>s*K D t s) (s,t) ∂τ ∂σ)=_
    rw [←integral_prod _ (hW'.congr hEq),integral_congr_ae hEq.symm]
    change (∫ z,(fun w : ℝ×ℝ=>weighted D w.1 w.2) z.swap ∂σ.prod τ)=_
    have hswap := integral_prod_swap (μ:=τ) (ν:=σ) (fun w : ℝ×ℝ=>weighted D w.1 w.2)
    exact hswap.trans ((integral_prod (μ:=τ.prod σ) (ν:=π) (leading D) hL).symm.trans hB)

end
end ColdStartV13.V0808TimeOriginalLeadingMean
#assert_standard_axioms ColdStartV13.V0808TimeOriginalLeadingMean.weighted_eq
#assert_standard_axioms ColdStartV13.V0808TimeOriginalLeadingMean.tape
#assert_standard_axioms ColdStartV13.V0808TimeOriginalLeadingMean.actual
