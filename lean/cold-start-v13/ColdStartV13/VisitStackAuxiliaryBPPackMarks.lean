import ColdStartV13.VisitStackAuxiliaryBPNativeLaw
import ColdStartV13.VisitTerminalExactMarkedTransport
import ColdStartV13.VisitJointPhaseDensityPullback

namespace ColdStartV13.VisitStackAuxiliaryBPPackMarks
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitTerminalActualUpperLaw ColdStartV13.VisitTerminalNativeUpperScores
open ColdStartV13.VisitTerminalCalibratedDirect ColdStartV13.RelativeDeBruijn
open ColdStartV13.VisitJointPhaseDensityPullback (map_density_pullback)
open ColdStartV13.VisitTerminalSameMarkedObservation
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitSubarrayCoordinates
noncomputable section
set_option maxHeartbeats 800000
variable {d m : ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "Q" => Block d m

def haar (d m : ℕ) : Measure (Block d m) := (vol d (m+1)).map pack

instance packedHaar : (haar d m).IsAddHaarMeasure := by
  let : (vol d (m+1)).IsAddHaarMeasure := by unfold vol; infer_instance
  exact (equiv d m).isAddHaarMeasure_map _

/-- Push both density versions onto the same packed Haar measure;
there is no density renormalization depending on Y or the old marks. -/
theorem density (f : S→ℝ) (hf : Measurable f) :
    (densityLaw (vol d (m+1)) f).map pack=
     densityLaw (haar d m) (f ∘ unpack) := by
  let E := (equiv d m).toHomeomorph.toMeasurableEquiv
  change (densityLaw (vol d (m+1)) f).map E=
     densityLaw ((vol d (m+1)).map E) (f ∘ E.symm)
  unfold densityLaw
  have hm : Measurable (fun q : Q=>ENNReal.ofReal (f (E.symm q))) :=
    (hf.comp E.symm.measurable).ennreal_ofReal
  simpa only [Function.comp_def,MeasurableEquiv.symm_apply_apply] using
    map_density_pullback (vol d (m+1)) E.measurable hm

/-- Pull a packed conditional score back to the literal old-state hi,
preserving the joint law of the old marked state and the observation. -/
theorem marked (μ : Measure S) [IsProbabilityMeasure μ]
    (η : Fin m→ℝ) (p : ℝ) (z w : Q→X)
    (hZ : StronglyMeasurable z) (hW : StronglyMeasurable w) :
    let σ := spareGain (spareCompletion η) (Fin.last m) (precisionGain p)
    let τ := Real.sqrt (1-σ^2)
    let ν := μ.prod (stdGaussian X)
    let π := (μ.map pack).prod (stdGaussian X)
    let O := hi (fun x : S=>x.1) (fun x i=>peek i.castSucc x) (peek (Fin.last m)) η p
    let T : (Q×X)→L[ℝ]Q := VisitTerminalNativeUpperScores.read σ τ
    Integrable (z ∘ Prod.fst) π →
    π[(z ∘ Prod.fst)|MeasurableSpace.comap T inferInstance]=ᵐ[π] (w ∘ T) →
    ν[(fun x=>z (pack x.1))|MeasurableSpace.comap O inferInstance]=ᵐ[ν] (w ∘ O) := by
  intro σ τ ν π O T iZ hCE
  have hP : Measurable (pack (d:=d) (m:=m)) := (equiv d m).continuous.measurable
  have hT : Measurable T := T.continuous.measurable
  let P := Prod.map (pack (d:=d) (m:=m)) (id : X→X)
  have hp : Measurable P := hP.prodMap measurable_id
  have hν : ν.map P=π := by
    have h := Measure.map_prod_map μ (stdGaussian X) hP (measurable_id : Measurable (id : X→X))
    rw [Measure.map_id] at h
    exact h.symm
  let : IsProbabilityMeasure (μ.map (pack (d:=d) (m:=m))) :=
    (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  have eO : O = T ∘ P := rfl
  have jo : ν.map (fun a=>(O a,pack a.1))=π.map (fun b=>(T b,b.1)) :=
    (Measure.map_map (hT.prodMk measurable_fst) hp).symm.trans
      (congrArg (Measure.map (fun b : Q×X=>(T b,b.1))) hν)
  exact VisitTerminalSameMarkedObservation.same ν π O (pack ∘ Prod.fst) T Prod.fst
    (eO.symm ▸ hT.comp hp) (hP.comp measurable_fst) hT measurable_fst
    jo z w hZ hW iZ hCE
end
end ColdStartV13.VisitStackAuxiliaryBPPackMarks
#print axioms ColdStartV13.VisitStackAuxiliaryBPPackMarks.density
#print axioms ColdStartV13.VisitStackAuxiliaryBPPackMarks.marked
