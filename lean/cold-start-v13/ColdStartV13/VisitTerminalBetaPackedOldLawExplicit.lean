import ColdStartV13.VisitTerminalBetaFullNativeB0Law
import ColdStartV13.VisitTerminalBetaFlatFreshLaw

namespace ColdStartV13.VisitTerminalBetaPackedOldLawExplicit
open MeasureTheory ProbabilityTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_contDiff)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X S pack)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
noncomputable section

/-- Expose the exact (previously existential) old B₀ Tame density
formula, evaluated on the original physical Option padding and actual
independent G₀. The positive Haar scalar is constant; it is the
same receiver for the native old-momentum cancellation. -/
theorem actual {m d : ℕ} (ν : Measure (S m d)) [ν.IsAddHaarMeasure]
    (μ : Measure (S m d)) (f : S m d→ℝ) (hμ : μ=densityLaw ν f) (hf : ContDiff ℝ 2 f)
    (hpos : ∀x,0<f x) (ht : TameRatio f 1) :
    let P := pack m d
    let ν' := (volume : Measure (X d)).prod (volume : Measure (New m d))
    ∃ c>0, let g := fun x : X d×New m d=>pairDensity f (P.symm x)*c
      (μ.prod (stdGaussian (X d))).map P=densityLaw ν' g ∧ ContDiff ℝ 2 g ∧
      TameRatio g 1 := by
  intro P ν'
  let n := ν.prod (volume : Measure (X d))
  let : n.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ν'.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hOrig : μ.prod (stdGaussian (X d))=densityLaw n (pairDensity f) := by
    rw [hμ]
    exact VisitTerminalBetaFlatFreshLaw.actual ν f hf.continuous.measurable (fun z=>(hpos z).le)
  obtain ⟨c,hc,hLaw,hT⟩ := VisitTerminalFirstProjectionLinearTame.linear n ν' P
    (pairDensity f) (VisitTerminalBetaAppendOldGaussianTame.source (E:=X d) f ht)
  refine ⟨c,hc,?_⟩
  refine ⟨(congrArg (fun ν₀=>ν₀.map P) hOrig).trans hLaw,?_,hT⟩
  exact (((hf.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)).comp
    P.symm.contDiff).mul contDiff_const

end
end ColdStartV13.VisitTerminalBetaPackedOldLawExplicit
#print axioms ColdStartV13.VisitTerminalBetaPackedOldLawExplicit.actual
