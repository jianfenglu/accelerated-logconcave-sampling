import ColdStartV13.VisitTerminalBetaPackedOldLawExplicit
import ColdStartV13.VisitTerminalBetaPackedOldMarkVector
import ColdStartV13.VisitTerminalBetaDensityVersion

namespace ColdStartV13.VisitTerminalBetaActualPackedScore
open MeasureTheory ProbabilityTheory
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBPPaddedMomentum (New)
open ColdStartV13.VisitTerminalBetaFullNativeB0Law (X S pack)
open ColdStartV13.VisitTerminalBetaPackedOldMarks (old)
open ColdStartV13.VisitTerminalBetaFlatWeakVectorField (field)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_pos)
noncomputable section

/-- The actual scheduled native B₀ density and the Haar-scaled
explicit old density are the same pointwise function. Consequently
the exact vector input in the signed Haar β theorem equals the
true prepack original relative momentum, with G₀ cancelled and G
unaltered. No measurable score version is substituted. -/
theorem actual {m d : ℕ} (ν : Measure (S m d)) [ν.IsAddHaarMeasure]
    (μ : Measure (S m d)) (f : S m d→ℝ) (hμ : μ=densityLaw ν f) (hf : ContDiff ℝ 2 f)
    (hf₀ : ∀x,0<f x) (ht : TameRatio f 1)
    (g : X d×New m d→ℝ) (hg : Continuous g) (hg₀ : ∀x,0<g x)
    (hOld : (μ.prod (stdGaussian (X d))).map (pack m d)=
      densityLaw ((volume : Measure (X d)).prod (volume : Measure (New m d))) g)
    (z : S m d×X d) (G : X d) (r : vec (Option (Fin (m+1)))) :
    field g ((pack m d) z,G) r=field f z (old r) := by
  obtain ⟨c,hc,hLaw,hC,_⟩ := VisitTerminalBetaPackedOldLawExplicit.actual ν μ f hμ hf hf₀ ht
  let P := pack m d
  let F := fun x : X d×New m d=>pairDensity f (P.symm x)*c
  let η := (volume : Measure (X d)).prod (volume : Measure (New m d))
  let : η.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hF₀ (x : X d×New m d) : 0≤F x :=
    (mul_pos (mul_pos (hf₀ (P.symm x).1) (stdDensity_pos (P.symm x).2)) hc).le
  have hIdent : g=F := VisitTerminalBetaDensityVersion.same η g F hg hC.continuous
    (fun x=>(hg₀ x).le) hF₀ (hOld.symm.trans hLaw)
  rw [hIdent]
  exact VisitTerminalBetaPackedOldMarkVector.actual f (hf.of_le (by norm_num)) hf₀ hc z G r

end
end ColdStartV13.VisitTerminalBetaActualPackedScore
#print axioms ColdStartV13.VisitTerminalBetaActualPackedScore.actual
