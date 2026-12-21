import ColdStartV13.VisitStackAuxiliaryBPActualRootOriginalBundle
import ColdStartV13.VisitStackAuxiliaryBPActualLocalContinuityBundle
import ColdStartV13.VisitFreshInitialLogPrices
import ColdStartV13.VisitFreshChartControls

namespace ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitCoefficientFreshRefresh (port)
open ColdStartV13.VisitFreshPiola (jac)
open ColdStartV13.VisitFreshOutputEnergy (liftMap liftMap_diff)
open ColdStartV13.VisitCoefficientInitialNativeLag (Matches logChart)
open ColdStartV13.VisitCoefficientInitialPiolaLift (split)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.GaussianSobolev (basisDir)
open ColdStartV13.VisitStackAuxiliaryCompactCoefficientRoot (rootScalar)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitStackAuxiliaryBPNativeRawCovector (rel)
open scoped ContDiff
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X

theorem fit (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (θ : X→X≃ᵐX)
    (hθ : Matches C t θ) :
    let ψ := fun y : Y=>θ y.1 y.2
    ContDiff ℝ 2 ψ ∧ (∀y,(jac ψ y).det≠0) ∧ ContDiff ℝ 2 (logChart C t θ) := by
  intro ψ
  have hA : 90≤C.A := by have := C.hA; omega
  have hv : 2*t∈Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨hψ,hc⟩ := VisitFreshChartControls.initial_control hA C.k16 rfl C.cut C.hk C.hsc
    C.hU C.hlip C.x₀ C.hmode (2*t) hv θ hθ
  obtain ⟨e,he,_,_,hj,_⟩ := VisitFreshInitialLogPrices.actual_initial_prices hA C.k16 rfl C.cut
    C.hk C.hsc C.hU C.hlip C.x₀ C.hmode (2*t) hv
  have hE : e=θ := by
    funext a
    apply MeasurableEquiv.ext
    funext z
    exact (he a z).trans (hθ a z).symm
  subst e
  have hs : 2*t/2=t := by ring
  simp only [hs] at hj
  change ContDiff ℝ 2 (logChart C t θ) at hj
  exact ⟨hψ.of_le (by norm_num : (2:ℕ∞ω)≤3),fun y=>(hc y).1.ne',hj⟩

/-- The actual packed finite-p root vector is continuous, with the
same raw likelihood and chart, by the exact original fibre. -/
theorem actual (C : Data d) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2))
    (E : State d (M C.p h)≃State d (M C.p h)) (hE : Continuous E.symm)
    (θ : X→X≃ᵐX) (hθ : Matches C t θ)
    (J : X→ℝ) (hJ : ContDiff ℝ 2 J) (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k)
    (hkP : ∀z,0<k z) (b : Fin (M C.p h)→ℝ) :
    Continuous (VisitStackAuxiliaryBPActualRootView.rootView C t E θ (rel J k b)) := by
  let ψ := fun y : Y=>θ y.1 y.2
  obtain ⟨hψ,hD,hj⟩ := fit C ht θ hθ
  let raw := rel J k b
  have hRaw : ContDiff ℝ 2 raw := VisitStackAuxiliaryBPActualLocalContinuous.raw J hJ k hk hkP b
  let n := physicalCount C.p h+VisitStackAuxiliaryFullLabels.size C.p h
  let x := E.symm ∘ (ColdStartV13.VisitTerminalActualUpperLaw.unpack (d:=d) (m:=n))
  let j := slot (p:=C.p) (h:=h) none
  let a := (fun x : State d (M C.p h)=>(x.1,readBlock j x.2)) ∘ x
  let P := (ContinuousLinearMap.inr ℝ X (ArraySpace (M C.p h) d)).comp (port j)
  let R := (ContinuousLinearMap.compL ℝ X (State d (M C.p h)) ℝ).flip P
  have cX : Continuous x := hE.comp (ColdStartV13.VisitTerminalActualUpperLaw.equiv d n).symm.continuous
  have cA : Continuous a := (continuous_fst.prodMk ((readBlock j).continuous.comp continuous_snd)).comp cX
  have cJ : Continuous (fun z=>(fderiv ℝ (logChart C t θ)) (a z)) :=
    (hj.continuous_fderiv (by norm_num)).comp cA
  have cL : Continuous (fun z=>liftMap ψ (a z)) :=
    (liftMap_diff ψ hψ hD).continuous.comp cA
  have cR : Continuous (fun z=>R (fderiv ℝ raw (x z))) :=
    R.continuous.comp ((hRaw.continuous_fderiv (by norm_num)).comp cX)
  change Continuous (fun z=>WithLp.toLp 2 (rootScalar C t θ (a z) (R (fderiv ℝ raw (x z)))))
  apply (PiLp.continuous_toLp 2 (fun _ : Bool×Fin d=>ℝ)).comp
  apply continuous_pi
  intro i
  let v := split (basisDir i)
  have cV : Continuous (fun z=>liftMap ψ (a z) v) := cL.clm_apply continuous_const
  exact (cJ.clm_apply cV).add (cR.clm_apply (cV.snd.sub continuous_const))

end
end ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous.fit
#print axioms ColdStartV13.VisitStackAuxiliaryBPActualRootContinuous.actual
