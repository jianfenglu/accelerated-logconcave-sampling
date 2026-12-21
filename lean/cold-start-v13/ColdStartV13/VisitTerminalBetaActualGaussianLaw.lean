import ColdStartV13.VisitTerminalBetaActualGaussianRow
import ColdStartV13.VisitTerminalBetaRawRowHaarDensity

namespace ColdStartV13.VisitTerminalBetaActualGaussianLaw
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalSpatialMotion ColdStartV13.VisitTerminalBetaRowNormal
open ColdStartV13.VisitTerminalBetaGaussianJet (center var)
noncomputable section

variable {S C E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [MeasurableSpace S]
  [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (C→L[ℝ]E)] [BorelSpace (C→L[ℝ]E)]

/-- Exact moving full native row law: first keep (Y,N) and read both
old physical directions e and d₀, then add only the original fresh G.
The pushforward is identical for this coupled β path, rather than
a fixed-h path with an independently changed momentum family. -/
theorem actual (μ : Measure (S×(C→L[ℝ]E))) [SFinite μ]
    (l e n : C) (χ b : ℝ) (he : inner ℝ e e=1) (hl : inner ℝ l l=1+χ)
    (hle : inner ℝ l e=1) :
    let M := fun x : S×(C→L[ℝ]E)=>( (x.1,x.2 n), (x.2 e,x.2 (e-l)) )
    let G := stdGaussian E
    let obs := fun x : ((S×E)×(E×E))×E=>
      (x.1.1,center x.1.2 b+sqrt (var χ b) • x.2)
    let T := fun x : (S×(C→L[ℝ]E))×E=>
      read (S:=S) n (betaPath e (e-l) b) (x.1.1,(x.1.2,x.2))
    let assoc : S×(E×E)→(S×E)×E := fun x=>((x.1,x.2.1),x.2.2)
    (μ.prod G).map (assoc ∘ T)=((μ.map M).prod G).map obs := by
  intro M G obs T assoc
  have hEval (r : C) : Measurable (fun z : S×(C→L[ℝ]E)=>z.2 r) :=
    (ContinuousLinearMap.apply ℝ E r).continuous.measurable.comp measurable_snd
  have hM : Measurable M :=
    (measurable_fst.prodMk (hEval n)).prodMk ((hEval e).prodMk (hEval (e-l)))
  have hObs : Measurable obs := by
    dsimp [obs,center,VisitTerminalBetaReadVelocity.row]
    fun_prop
  have hComp : assoc ∘ T=obs ∘ Prod.map M (id:E→E) := by
    funext x
    change assoc (read (S:=S) n (betaPath e (e-l) b) (x.1.1,(x.1.2,x.2)))=_
    rw [(VisitTerminalBetaActualGaussianRow.actual l e n χ b he hl hle
      (x.1.1,(x.1.2,x.2))).2]
    rfl
  rw [hComp,←Measure.map_map hObs (hM.prodMap measurable_id),
    ←Measure.map_prod_map μ G hM measurable_id,Measure.map_id]

end
end ColdStartV13.VisitTerminalBetaActualGaussianLaw
#print axioms ColdStartV13.VisitTerminalBetaActualGaussianLaw.actual
