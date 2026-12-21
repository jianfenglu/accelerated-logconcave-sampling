import ColdStartV13.VisitStackAuxiliaryBPZCE
import ColdStartV13.VisitTerminalOriginalPhaseVectors
import ColdStartV13.ComparisonMomentStep

namespace ColdStartV13.VisitTerminalRoughZCE
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalActualUpperLaw
open ColdStartV13.VisitTerminalCalibratedDirect (hi measurable_hi)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitTerminalPaddedFrame (ldir)
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitActualNativeMomentumEnergy
open ColdStartV13.VisitActualPhaseMomentumL2 (continuous_score)
open ColdStartV13.VisitAmbientGainPDE (raw)
open ColdStartV13.VisitChartContinuity ColdStartV13.RelativeDeBruijn
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.ComparisonMomentStep (prod_hasMoment std_hasMoment)
open ColdStartV13.VisitTerminalRowMarkMoments (idFour)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open scoped ENNReal ContDiff NNReal Gradient
noncomputable section
set_option maxHeartbeats 900000
variable {d n : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

/-- All integrability needed by the original normalized spare CE is
paid under the original unit and finite-p tapes. In particular the
upper mark is tested on the actual hi output with the same chosen k,
and the spare has a genuine first moment under that same output law. -/
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (η : Fin n→ℝ) (hη : ∑j,(η j)^2≤1/128) {p : ℝ} (hp : 10≤p)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀x,0<k x)
    (C : S≃S) (hC : ContDiff ℝ 3 C) (hI : ContDiff ℝ 3 C.symm)
    (hS : ∀x,peek (Fin.last n) (C x)=peek (Fin.last n) x)
    (hT : ∀x w,C (x+atom (Fin.last n) w)=C x+atom (Fin.last n) w)
    (μ : Measure S) [IsProbabilityMeasure μ] (hm : HasMoment μ)
    (f : S→ℝ) (hf : ContDiff ℝ 2 f) (hfP : ∀x,0<f x) (h4 : fourth μ f≠⊤)
    (hμ : μ=densityLaw (vol d (n+1)) f)
    (J : X→ℝ) {K : NNReal} (hJ : LipschitzWith K (gradient J))
    (Γ : Measure S) :
    let β := precisionGain p
    let b := observedColumn (spareCompletion η) (Fin.last n) β
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last n)) η p
    let W := observedMark k p b C
    Γ=densityLaw ((stdGaussian X).prod (stdGaussian A)) (fun x=>k (WithLp.toLp 2 (rawRead b x))) →
    (μ.prod γ).map O=(Γ.map C).map pack →
    MemLp ((W ∘ unpack) ∘ O) 2 (μ.prod γ) →
    (μ.prod γ)[(momentum f (ldir η) ∘ Prod.fst)|MeasurableSpace.comap O inferInstance]=ᵐ[μ.prod γ]
      (W ∘ unpack ∘ O) := by
  intro β b O W hΓ hPush hW
  let σ := spareGain (spareCompletion η) (Fin.last n) β
  let τ := Real.sqrt (1-σ^2)
  let ν := densityLaw (vol d (n+1)) (obs C (raw k b))
  have hNew := (VisitStackAuxiliaryBPPackedDensityLaw.upper Γ b k hk hkP hΓ C hC hI).1
  have hLaw : (μ.prod γ).map O=ν.map pack := hPush.trans (congrArg (fun u=>u.map pack) hNew)
  have mp : Measurable (pack (d:=d) (m:=n)) := (equiv d n).continuous.measurable
  have mO : Measurable O :=
    (measurable_hi (fun x : S=>x.1) measurable_fst (fun x i=>peek i.castSucc x)
      (Measurable.of_eval fun i=>(peek i.castSucc).continuous.measurable)
      (peek (Fin.last n)) (peek (Fin.last n)).continuous.measurable η).comp
      (measurable_const.prodMk measurable_id)
  have transfer (V:S→X) (cV:Continuous V)
      (hV:Integrable ((V ∘ unpack) ∘ O) (μ.prod γ)) : Integrable V ν := by
    let Q : B→X := V ∘ unpack
    have cQ : Continuous Q := cV.comp (equiv d n).symm.continuous
    have hQ : Integrable Q ((μ.prod γ).map O) :=
      (integrable_map_measure cQ.stronglyMeasurable.aestronglyMeasurable mO.aemeasurable).2 hV
    rw [hLaw] at hQ
    have h' := (integrable_map_measure cQ.stronglyMeasurable.aestronglyMeasurable mp.aemeasurable).1 hQ
    exact h'.congr (ae_of_all ν (fun x=>congrArg V ((equiv d n).left_inv x)))
  have cRead : Continuous (rawRead (d:=d) b) :=
    continuous_fst.prodMk ((lift b).adjoint.continuous.comp continuous_snd)
  have cW : Continuous W := by
    unfold W observedMark
    exact (toDual ℝ X).symm.continuous.comp
      ((continuous_score k hk hkP p).comp (cRead.comp hI.continuous))
  have iW : Integrable W ν := transfer W cW (hW.integrable (by norm_num))
  let L : (S×X)→L[ℝ]X :=
    σ • ((peek (Fin.last n)).comp (ContinuousLinearMap.fst ℝ S X)) +
    τ • ContinuousLinearMap.snd ℝ S X
  have iL : Integrable (⇑L) (μ.prod γ) :=
    ((idFour (prod_hasMoment hm (std_hasMoment (E:=X)))).continuousLinearMap_comp L).integrable (by norm_num)
  have iS : Integrable (peek (Fin.last n)) ν := by
    apply transfer _ (peek (Fin.last n)).continuous
    refine iL.congr (ae_of_all _ (fun q=>?_))
    have eq := congrArg Prod.snd ((equiv d n).right_inv (O q))
    exact eq.symm
  obtain ⟨cZ,iZ⟩ := (VisitTerminalOriginalPhaseVectors.actual μ hm f hf hfP h4 J hJ).1 (ldir η)
  exact VisitStackAuxiliaryBPZCE.actual P hr η hp k hk hkP C hC hI hS hT μ f hf hfP hμ hη hLaw
    cZ (iZ.integrable (by norm_num)) iW iS
end
end ColdStartV13.VisitTerminalRoughZCE
#print axioms ColdStartV13.VisitTerminalRoughZCE.actual
