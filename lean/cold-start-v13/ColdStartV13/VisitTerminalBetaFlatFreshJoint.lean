import ColdStartV13.VisitTerminalBetaFlatFreshRead

namespace ColdStartV13.VisitTerminalBetaFlatFreshJoint
open Real WithLp MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New pack)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalRankLift (gain)
noncomputable section

/-- The marked pushforward retains the whole original packed old tape,
not just its observed marginal. Existing same-mark CE transport can
therefore use the native l and e−l scores without choosing a new a.e.
conditional version. Both G₀ and G are the original inputs. -/
theorem actual {m d : ℕ} (μ : Measure (State d (m+1))) [IsProbabilityMeasure μ]
    (n e l : C m) (χ : ℝ) {p : ℝ} (hp : 0<p) (he : inner ℝ e e=1)
    (hd : inner ℝ (e-l) (e-l)=χ) (hed : inner ℝ e (e-l)=0) :
    let b := gain p
    let γ := stdGaussian (Space d)
    let U := fun z : Z m d=>(z.1.1,pack m d (toLp 2 (z.1.2,z.2)))
    let H := fun z : Z m d×Space d=>(side n z.1,
      VisitTerminalMarkedBayes.center b (1/p) (pair e l z.1)+
        sqrt (VisitTerminalRowLikelihood.var b χ p (1/p)) • z.2)
    let T := read (Y:=Space d) (J:=Fin d) n (betaPath e (e-l) b)
    ((μ.prod γ).prod γ).map (fun z=>(H z,U z.1)) =
      (((μ.prod γ).map U).prod γ).map (fun z=>(T z,z.1)) := by
  intro b γ U H T
  let M := μ.prod γ
  let B := Prod.map U (id : Space d→Space d)
  let A := fun z : (Space d×New m d)×Space d=>(T z,z.1)
  have hP : Measurable (fun z : Z m d=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hU : Measurable U :=
    (measurable_fst.comp measurable_fst).prodMk
      ((pack m d).continuous.measurable.comp ((WithLp.measurable_toLp 2 _).comp hP))
  have hA : Measurable A := T.continuous.measurable.prodMk measurable_fst
  have hM : (M.prod γ).map B=(M.map U).prod γ := by
    simpa only [B,Measure.map_id] using
      (Measure.map_prod_map M γ hU (measurable_id : Measurable (id : Space d→Space d))).symm
  have hR : A ∘ B=fun z : Z m d×Space d=>(H z,U z.1) := by
    funext z
    exact Prod.ext (VisitTerminalBetaFlatFreshRead.actual n e l χ hp he hd hed z.1 z.2) rfl
  rw [←hR,←Measure.map_map hA (hU.prodMap measurable_id),hM]

end
end ColdStartV13.VisitTerminalBetaFlatFreshJoint
#print axioms ColdStartV13.VisitTerminalBetaFlatFreshJoint.actual
