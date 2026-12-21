import ColdStartV13.VisitGeneralObservedSide
namespace ColdStartV13.VisitTerminalLiveSignedMixedWindow
open Set Filter MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitGeneralGainClock (time)
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitGeneralMixedNormalize (price)
open scoped ENNReal MeasureTheory ProbabilityTheory Gradient
noncomputable section
set_option maxHeartbeats 905000
variable {N I:Type*}[MeasurableSpace N][Fintype I][DecidableEq I]
local notation "X"=>V I

/-- Preserve the manuscript’s full upper window when restricting the
actual original lower signed derivative to 0<h<1/p. The absolute
value is of the N-average of the combined mixed term, not of either
pointwise trace. -/
theorem actual (P:Measure N)[IsProbabilityMeasure P](S:N→Frame I I)
    (high:Kernel N (X×X))[IsMarkovKernel high](hHigh:∀N,high N=(S N).μ)
    {a v C L h A B:ℝ}(ha:10≤a)(hv:v∈Icc (a+2) (a+3))
    (hC:0≤C)(hL:1≤L)(hd:0<dimension I)(hdl:log (dimension I)≤L)(hi:v≤100*L+13)
    (hR:∀N,Regular (S N) a v (1/8) (1/2))
    (Q:ℝ→ℝ):
    let F:=fun q:N×(X×X)=>‖(S q.1).ψ q.2‖^2
    let U:=fun q:N×(X×X)=>‖(S q.1).pos v q.2‖^2
    let W:=fun q:N×(X×X)=>‖(S q.1).weighted v q.2‖^2
    let Z:=fun q:N×(X×X)=>‖(S q.1).pos v q.2-gradient (S q.1).J q.2.1‖^4
    Measurable (fun q:N×ℝ=>time (S q.1).gain v q.2) →
    Measurable (fun q:(N×ℝ)×(X×X)=>(S q.1.1).pay v q.1.2 q.2) →
    Integrable F (P ⊗ₘ high) → Integrable U (P ⊗ₘ high) → Integrable W (P ⊗ₘ high) →
    Integrable Z (P ⊗ₘ high) → (∫z,Z z ∂P ⊗ₘ high)≤(2:ℝ)^(L*C) →
    (∫z,F z ∂P ⊗ₘ high)≤A → (∫z,U z+W z ∂P ⊗ₘ high)≤B →
    (∀p∈Icc a (a+1),Q p=if h<1/p then |∫N,(S N).E v p ∂P| else 0) →
    IntegrableOn Q (Icc a (a+1)) ∧
    (∫p in Icc a (a+1),Q p) ≤ 4*price C L (1/8) (1/2)*sqrt A*sqrt (B+(2:ℝ)^(-4*L)):=by
  intro F U W Z mT mPay iF iU iW iZ bZ bF bG eQ
  obtain ⟨_,iE,eB⟩:=VisitGeneralObservedSide.integrated P S high hHigh ha hv hC hL hd hdl hi
    (ae_of_all _ hR) mT mPay iF iU iW iZ bZ
  let Y:=fun p=>|∫N,(S N).E v p ∂P|
  let K:={p:ℝ|h<1/p}
  have mK:MeasurableSet K:=measurableSet_lt measurable_const (measurable_const.div measurable_id)
  have bQ:EqOn Q (K.indicator Y) (Icc a (a+1)):=fun p hp=>eQ p hp
  have iY:IntegrableOn Y (Icc a (a+1)):=iE.abs
  have iQ:IntegrableOn Q (Icc a (a+1)):=(iY.indicator mK).congr_fun bQ.symm measurableSet_Icc
  refine ⟨iQ,?_⟩
  have hR₀:0≤price C L (1/8) (1/2):=by
    unfold price VisitGeneralMixedNormalize.priceCore VisitGeneralSelectedBudget.cap
    have hL₀:0≤L:=by linarith
    positivity
  calc
    _ ≤ ∫p in Icc a (a+1),Y p:=by
      apply setIntegral_mono_on iQ iY measurableSet_Icc
      intro p hp
      rw [eQ p hp]
      split
      · rfl
      · exact abs_nonneg _
    _ ≤ _:=eB.trans (by gcongr)
end
end ColdStartV13.VisitTerminalLiveSignedMixedWindow
#print axioms ColdStartV13.VisitTerminalLiveSignedMixedWindow.actual
