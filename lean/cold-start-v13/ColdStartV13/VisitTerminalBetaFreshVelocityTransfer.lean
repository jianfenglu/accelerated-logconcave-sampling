import ColdStartV13.VisitTerminalBetaFreshRecoverOld
import ColdStartV13.VisitTerminalExactMarkedTransport
import ColdStartV13.VisitTerminalOriginalPhaseVectors

namespace ColdStartV13.VisitTerminalBetaFreshVelocityTransfer
open Real WithLp MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New pack)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalBetaFreshRecoverOld (old old_cont)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
noncomputable section

/-- The true already differentiated noisy score at h=1/p transfers to
the flattened moving-beta Haar bank. Old l and e−l marks are literal
momentum of the same original f, and only the equality of the entire
read/old-source joint law is used. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (f : State d (m+1)→ℝ) (n e l : C m) (χ : ℝ) {p : ℝ} (hp : 0<p)
    (he : inner ℝ e e=1) (hd : inner ℝ (e-l) (e-l)=χ) (hed : inner ℝ e (e-l)=0)
    (cL : Continuous (momentum f l)) (cD : Continuous (momentum f (e-l)))
    (iL : Integrable (momentum f l) μ) (iD : Integrable (momentum f (e-l)) μ)
    (w : (Space d×Space d)×Space d→Space d) (hW : StronglyMeasurable w) :
    let b := gain p
    let γ := stdGaussian (Space d)
    let U := fun z : Z m d=>(z.1.1,pack m d (toLp 2 (z.1.2,z.2)))
    let H := fun z : Z m d×Space d=>(side n z.1,
      VisitTerminalMarkedBayes.center b (1/p) (pair e l z.1)+
        sqrt (VisitTerminalRowLikelihood.var b χ p (1/p)) • z.2)
    let T := read (Y:=Space d) (J:=Fin d) n (betaPath e (e-l) b)
    let P := ((μ.prod γ).map U).prod γ
    let L := (μ.prod γ).prod γ
    let F := fun z=>b • (momentum f l z+(1+1/p) • momentum f (e-l) z)
    L[(fun z=>F z.1.1)|MeasurableSpace.comap H inferInstance]=ᵐ[L] (fun z=>w (H z)) →
      P[(fun z=>F (old m d z.1))|MeasurableSpace.comap T inferInstance]=ᵐ[P] (fun z=>w (T z)) := by
  intro b γ U H T P L F hRawCE
  have hU : Measurable U := by
    dsimp only [U]
    have hP : Measurable (fun z : Z m d=>(z.1.2,z.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact (measurable_fst.comp measurable_fst).prodMk
      ((pack m d).continuous.measurable.comp ((WithLp.measurable_toLp 2 _).comp hP))
  have hH : Measurable H := by dsimp only [H,VisitTerminalMarkedBayes.center]; fun_prop
  let : IsProbabilityMeasure ((μ.prod γ).map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (((μ.prod γ).map U).prod γ))
  let : IsProbabilityMeasure L := inferInstanceAs (IsProbabilityMeasure ((μ.prod γ).prod γ))
  have hF : StronglyMeasurable F :=
    ((cL.add (cD.const_smul (1+1/p))).const_smul b).stronglyMeasurable
  have iF : Integrable F μ := Integrable.smul b (iL.add (Integrable.smul (1+1/p) iD))
  have iFR : Integrable (fun z : Z m d×Space d=>F z.1.1) L :=
    (iF.comp_fst γ).comp_fst γ
  have hJoint := VisitTerminalBetaFreshRecoverOld.actual μ n e l χ hp he hd hed
  exact VisitTerminalSameMarkedObservation.same P L T (fun z=>old m d z.1)
    H (fun z=>z.1.1) T.continuous.measurable
    ((old_cont m d).measurable.comp measurable_fst) hH (measurable_fst.comp measurable_fst)
    hJoint.symm F w hF hW iFR hRawCE

end
end ColdStartV13.VisitTerminalBetaFreshVelocityTransfer
#print axioms ColdStartV13.VisitTerminalBetaFreshVelocityTransfer.actual
