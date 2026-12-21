import ColdStartV13.VisitTerminalBetaFlatFreshJoint

namespace ColdStartV13.VisitTerminalBetaDiagonalObservedLaw
open Real WithLp MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New pack)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalMarkedBayes (center)
open ColdStartV13.VisitTerminalRowLikelihood (var)
noncomputable section

/-- The exact moving-beta terminal law at b=β(p) is the original
fixed-N physical h=1/p law, as measures on the original Y,N,O bank.
This is merely projection of the already proved, unchanged joint
law with the whole old physical array. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (n e l : C m) (χ : ℝ) {p : ℝ} (hp : 0<p) (he : inner ℝ e e=1)
    (hd : inner ℝ (e-l) (e-l)=χ) (hed : inner ℝ e (e-l)=0) :
    let X := Space d
    let b := gain p
    let γ := stdGaussian X
    let U := fun z : Z m d=>(z.1.1,pack m d (toLp 2 (z.1.2,z.2)))
    let H := fun z : Z m d×X=>(side n z.1,center b (1/p) (pair e l z.1)+sqrt (var b χ p (1/p)) • z.2)
    let T := read (Y:=X) (J:=Fin d) n (betaPath e (e-l) b)
    let P := ((μ.prod γ).map U).prod γ
    let Q := (μ.prod γ).prod γ
    P.map T=Q.map H := by
  intro X b γ U H T P Q
  have hP : Measurable (fun z : Z m d=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hU : Measurable U :=
    (measurable_fst.comp measurable_fst).prodMk
      ((pack m d).continuous.measurable.comp ((WithLp.measurable_toLp 2 _).comp hP))
  have hH : Measurable H := by dsimp only [H,VisitTerminalMarkedBayes.center]; fun_prop
  have hT : Measurable T := T.continuous.measurable
  have hJ : Q.map (fun z=>(H z,U z.1))=P.map (fun z=>(T z,z.1)) :=
    VisitTerminalBetaFlatFreshJoint.actual μ n e l χ hp he hd hed
  let A : ((X×X)×X)×(X×New m d)→(X×X)×X := Prod.fst
  have hE := congrArg (Measure.map A) hJ
  have hAm : Measurable A := measurable_fst
  have hHQ : Measurable (fun z : Z m d×X=>(H z,U z.1)) :=
    hH.prodMk (hU.comp measurable_fst)
  have hTP : Measurable (fun z : (X×New m d)×X=>(T z,z.1)) :=
    hT.prodMk measurable_fst
  rw [Measure.map_map hAm hHQ,Measure.map_map hAm hTP] at hE
  exact hE.symm

end
end ColdStartV13.VisitTerminalBetaDiagonalObservedLaw
#print axioms ColdStartV13.VisitTerminalBetaDiagonalObservedLaw.actual
