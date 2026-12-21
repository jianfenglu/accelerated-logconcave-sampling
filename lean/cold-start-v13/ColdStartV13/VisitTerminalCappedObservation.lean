import ColdStartV13.VisitTerminalCappedBracket
import ColdStartV13.VisitGeneralObservedSide
import ColdStartV13.VisitScaledPrecisionGain
namespace ColdStartV13.VisitTerminalCappedObservation
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitGeneralGainClock
open ColdStartV13.VisitMatrixEntropyEndpoints (dimension)
open ColdStartV13.VisitScaledPrecisionGain ColdStartV13.VisitTerminalCappedBracket
open ColdStartV13.VisitPrecisionAverage ColdStartV13.OuterTableColumns
open scoped ProbabilityTheory MeasureTheory ENNReal Gradient
noncomputable section
variable {I K Θ : Type*} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K] [MeasurableSpace Θ]
local notation "X" => V I
local notation "Sx" => X×X
set_option maxHeartbeats 650000
/-- Inputs from one actual physical disintegration, not a per-side fourth moment or a
mixed-bracket bound. The high reference potential and the complete mark may depend on the side. -/
structure NativeWindow (P : Measure Θ) [IsProbabilityMeasure P]
    (χ h a v σ η C L : ℝ) (Q F G : ℝ→ℝ) where
  rows : Θ→Frame I K
  upper : Kernel Θ Sx
  [markov : IsMarkovKernel upper]
  law : ∀θ,upper θ=(rows θ).μ
  physicalGain : ∀θ, (rows θ).gain=scaledGain χ h
  regular : ∀ᵐθ∂P,Regular (rows θ) a v σ η
  mixedMeas : Measurable (fun q : (Θ×ℝ)×Sx=>(rows q.1.1).pay v q.1.2 q.2)
  markL1 : Integrable (fun q:Θ×Sx=>‖(rows q.1).ψ q.2‖^2) (P ⊗ₘ upper)
  posL1 : Integrable (fun q:Θ×Sx=>‖(rows q.1).pos v q.2‖^2) (P ⊗ₘ upper)
  curvL1 : Integrable (fun q:Θ×Sx=>‖(rows q.1).weighted v q.2‖^2) (P ⊗ₘ upper)
  fourthL1 : Integrable (fun q:Θ×Sx=>‖(rows q.1).pos v q.2-gradient (rows q.1).J q.2.1‖^4) (P ⊗ₘ upper)
  fourthPrice : (∫q,‖(rows q.1).pos v q.2-gradient (rows q.1).J q.2.1‖^4 ∂P ⊗ₘ upper)≤(2:ℝ)^(L*C)
  sameLower : ∀p∈Icc a (a+1),Q p=|∫θ,(rows θ).E v p ∂P|
  markPrice : (∫q,‖(rows q.1).ψ q.2‖^2 ∂P ⊗ₘ upper)≤F v
  curvaturePrice : (∫q,‖(rows q.1).pos v q.2‖^2+‖(rows q.1).weighted v q.2‖^2 ∂P ⊗ₘ upper)≤G v
theorem actual (P : Measure Θ) [IsProbabilityMeasure P] (Q F G : ℝ→ℝ)
    (hq : Measurable Q) (hf : Measurable F) (hg : Measurable G)
    (hq0 : ∀p,0≤Q p) (hf0 : ∀p,0≤F p) (hg0 : ∀p,0≤G p)
    (L : ℕ) (hL : 1≤L) {C S χ h σ η : ℝ} (hC : 0≤C) (hS : 1≤S) (hh : 0<h) (hh₁ : h≤1/10)
    (hd : 0<dimension I) (hdl : log (dimension I)≤L)
    (hc : 0≤VisitGeneralMixedNormalize.price C L σ η)
    (hFI : Integrable F (bracketMeasure L)) (hGI : Integrable G (bracketMeasure L))
    (win : ∀j : ℕ, j<100*L→let a := 10+(j:ℝ)
      a≤1/h → ∀v∈Icc (a+2) (a+3), h*(v+2)≤3/2 →
        NativeWindow (I:=I) (K:=K) P χ h a v σ η C L Q F G) :
    let ε := (2:ℝ)^(-4*(L:ℝ))
    (∀v∈Ioc (endPoint L) (endPoint L+2), F v≤(2:ℝ)^(20*(L:ℝ))*S ∧ G v+ε≤(2:ℝ)^(20*(L:ℝ))*S) →
    Integrable (cut h Q) (bracketMeasure L) ∧
    (∫p,cut h Q p ∂bracketMeasure L) ≤ (2*(4*VisitGeneralMixedNormalize.price C L σ η)*exp 3)*
      √((∫p,F p ∂bracketMeasure L)+ε*S)*√((∫p,G p ∂bracketMeasure L)+ε*S) := by
  intro ε hend
  apply VisitTerminalCappedBracket.actual Q F G hq hf hg hq0 hf0 hg0 L hL (by positivity) hS hh hh₁ hFI hGI _ hend
  intro j hj a ha v hv hpad
  let d := win j hj ha v hv hpad
  let := d.markov
  have hjR : (j:ℝ)+1≤100*(L:ℝ) := by exact_mod_cast (show j+1≤100*L by omega)
  have hvl : v≤100*(L:ℝ)+13 := by dsimp [a] at hv; linarith [hv.2]
  have ht : Measurable (fun q:Θ×ℝ=>time (d.rows q.1).gain v q.2) := by
    simp only [d.physicalGain,time,scaledGain]; fun_prop
  have hr := VisitGeneralObservedSide.integrated P d.rows d.upper d.law (a:=a) (v:=v) (σ:=σ) (η:=η)
    (by dsimp [a]; linarith [show (0:ℝ)≤j by positivity]) hv hC (by exact_mod_cast hL) hd hdl hvl d.regular ht d.mixedMeas d.markL1
    d.posL1 d.curvL1 d.fourthL1 d.fourthPrice
  obtain ⟨_,hI,hB⟩ := hr
  have heq := d.sameLower
  have hIQ : IntegrableOn Q (Icc a (a+1)) := IntegrableOn.congr_fun hI.abs (fun p hp=>(heq p hp).symm) measurableSet_Icc
  refine ⟨hIQ,?_⟩
  rw [setIntegral_congr_fun measurableSet_Icc heq]
  refine hB.trans ?_
  gcongr
  · exact d.markPrice
  · exact d.curvaturePrice
end
end ColdStartV13.VisitTerminalCappedObservation
#print axioms ColdStartV13.VisitTerminalCappedObservation.actual
