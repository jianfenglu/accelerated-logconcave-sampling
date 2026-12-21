import ColdStartV13.VisitTerminalBetaFlatFreshJoint

namespace ColdStartV13.VisitTerminalBetaFreshRecoverOld
open Real WithLp MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitTerminalPaddedFrame (C)
open ColdStartV13.VisitTerminalBPPaddedMomentum (Old New pack)
open ColdStartV13.VisitTerminalFrozenSide (Z side pair)
open ColdStartV13.VisitTerminalBetaFlatWeakFrame (read)
open ColdStartV13.VisitTerminalBetaRowNormal (betaPath)
open ColdStartV13.VisitTerminalRankLift (gain)
noncomputable section

def old (m d : ℕ) (z : Space d×New m d) : State d (m+1) :=
  (z.1,((pack m d).symm z.2).ofLp.1)

theorem old_cont (m d : ℕ) : Continuous (old m d) := by
  let Q := WithLp.prodContinuousLinearEquiv 2 ℝ (ArraySpace (m+1) d) (Space d)
  change Continuous (fun z : Space d×New m d=>(z.1,(Q ((pack m d).symm z.2)).1))
  exact continuous_fst.prodMk
    (continuous_fst.comp (Q.continuous.comp ((pack m d).symm.continuous.comp continuous_snd)))

@[simp] theorem old_pack {m d : ℕ} (z : Z m d) :
    old m d (z.1.1,pack m d (toLp 2 (z.1.2,z.2)))=z.1 := by
  change (z.1.1,((pack m d).symm (pack m d (toLp 2 (z.1.2,z.2)))).ofLp.1)=z.1
  exact congrArg (fun w : Old m d=>(z.1.1,w.ofLp.1))
    ((pack m d).symm_apply_apply (toLp 2 (z.1.2,z.2)))

/-- Exact jointly marked old source for SameMarkedObservation.same.
Projecting the flattened old bank back before either Gaussian agrees
pointwise with the native raw score input. Thus the old physical marks
may be arbitrary measurable functions of the original Y,A′,S law. -/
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
    ((μ.prod γ).prod γ).map (fun z=>(H z,z.1.1)) =
      (((μ.prod γ).map U).prod γ).map (fun z=>(T z,old m d z.1)) := by
  intro b γ U H T
  let L := (μ.prod γ).prod γ
  let P := ((μ.prod γ).map U).prod γ
  let A := fun z : Z m d×Space d=>(H z,U z.1)
  let B := fun z : (Space d×New m d)×Space d=>(T z,z.1)
  let E := Prod.map (id : (Space d×Space d)×Space d→(Space d×Space d)×Space d) (old m d)
  have hU : Measurable U := by
    dsimp only [U]
    have hP : Measurable (fun z : Z m d=>(z.1.2,z.2)) :=
      (measurable_snd.comp measurable_fst).prodMk measurable_snd
    exact (measurable_fst.comp measurable_fst).prodMk
      ((pack m d).continuous.measurable.comp ((WithLp.measurable_toLp 2 _).comp hP))
  have hO : Measurable H := by dsimp only [H,VisitTerminalMarkedBayes.center]; fun_prop
  have hA : Measurable A := hO.prodMk (hU.comp measurable_fst)
  have hB : Measurable B := T.continuous.measurable.prodMk measurable_fst
  have hE : Measurable E := measurable_id.prodMap (old_cont m d).measurable
  have hLaw : L.map A=P.map B := VisitTerminalBetaFlatFreshJoint.actual μ n e l χ hp he hd hed
  have hR : E ∘ A=fun z : Z m d×Space d=>(H z,z.1.1) := by
    funext z
    exact Prod.ext rfl (old_pack z.1)
  change L.map (fun z=>(H z,z.1.1))=P.map (E ∘ B)
  rw [←hR,←Measure.map_map hE hA,←Measure.map_map hE hB,hLaw]

end
end ColdStartV13.VisitTerminalBetaFreshRecoverOld
#print axioms ColdStartV13.VisitTerminalBetaFreshRecoverOld.actual
