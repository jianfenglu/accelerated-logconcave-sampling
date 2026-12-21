import ColdStartV13.VisitTerminalBetaFreshVelocityTransfer

namespace ColdStartV13.VisitTerminalBetaDiagonalOriginalMomentum
open Real WithLp MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalPaddedFrame (act ldir ncol rho dirs)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New pack)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalBetaFreshRecoverOld (old)
open ColdStartV13.VisitTerminalOriginalPhaseVectors (momentum)
open ColdStartV13.VisitPostChartFourthTransport (fourth)
open ColdStartV13.ExponentialSquareMoment (HasMoment)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitTerminalRowLikelihood (var)
open scoped ENNReal
noncomputable section

/-- Literal lower native momentum on the actual diagonal h=1/p after
flattening the same two Gaussian banks. The old marks and their fourth
on the original phase discharge the CE scaling, not a new score or
a changed terminal observation. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (hm : HasMoment μ) (f : State d (m+1)→ℝ) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀x,0<f x) (h4 : fourth μ f≠⊤)
    (J : Space d→ℝ) {L : NNReal} (hJL : LipschitzWith L (gradient J))
    (η : Fin m→ℝ) (i : Fin m) (hη : ∑j,(η j)^2≤1/128)
    {p : ℝ} (hp : 10≤p) (w : (Space d×Space d)×Space d→Space d) (hw : Continuous w) :
    let X := Space d
    let n := ncol η i
    let e := act η
    let l := ldir η
    let χ := (rho η)⁻¹^2
    let b := gain p
    let γ := stdGaussian X
    let U := fun z : Z m d=>(z.1.1,pack m d (toLp 2 (z.1.2,z.2)))
    let H := fun z : Z m d×X=>(side n z.1,center b (1/p) (pair e l z.1)+sqrt (var b χ p (1/p)) • z.2)
    let T := read (Y:=X) (J:=Fin d) n (betaPath e (e-l) b)
    let P := ((μ.prod γ).map U).prod γ
    let ν := (μ.prod γ).prod γ
    let A := fun z : State d (m+1)=>momentum f l z+(1+1/p) • momentum f (e-l) z
    let Q := fun z : Z m d×X=>A z.1.1
    (fun z=>w (H z))=ᵐ[ν] (fun z=>b • ν[Q|MeasurableSpace.comap H inferInstance] z) →
      (fun z=>w (T z))=ᵐ[P]
        P[(fun z=>b • A (old m d z.1))|MeasurableSpace.comap T inferInstance] := by
  intro X n e l χ b γ U H T P ν A Q hRaw
  have hp₀ : 0<p := by linarith
  have hs := dirs η i hη
  have he : inner ℝ e e=1 := hs.1
  have hll : inner ℝ l l=1+χ := hs.2.1
  have hle : inner ℝ l e=1 := hs.2.2.1
  have hel : inner ℝ e l=1 := (real_inner_comm _ _).trans hle
  have hd : inner ℝ (e-l) (e-l)=χ := by
    simp only [inner_sub_left,inner_sub_right,he,hll,hle,hel]
    ring
  have hed : inner ℝ e (e-l)=0 := by rw [inner_sub_right,he,hel,sub_self]
  have hOld := (VisitTerminalOriginalPhaseVectors.actual μ hm f hf hf₀ h4 J hJL).1
  have hScaled : ν[(fun z=>b • A z.1.1)|MeasurableSpace.comap H inferInstance]=ᵐ[ν] (fun z=>w (H z)) := by
    have h := MeasureTheory.condExp_smul (μ:=ν) b Q (MeasurableSpace.comap H inferInstance)
    exact h.trans hRaw.symm
  exact (VisitTerminalBetaFreshVelocityTransfer.actual μ f n e l χ hp₀ he hd hed
    (hOld l).1 (hOld (e-l)).1 ((hOld l).2.integrable (by norm_num))
    ((hOld (e-l)).2.integrable (by norm_num)) w hw.stronglyMeasurable hScaled).symm

end
end ColdStartV13.VisitTerminalBetaDiagonalOriginalMomentum
#print axioms ColdStartV13.VisitTerminalBetaDiagonalOriginalMomentum.actual
