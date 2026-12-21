import ColdStartV13.V0903QuantitativeTensorScore
import ColdStartV13.VisitTerminalBetaFullNativeB0Law

/-! An explicit positive density for the *same* upper selected law
plus its unused standard Gaussian in any orthogonal padded read.
The Haar normalization is constant and drops out of the array score. -/
namespace ColdStartV13.V0903QuantitativePaddedLaw
open MeasureTheory ProbabilityTheory Real WithLp
open ContinuousLinearEquiv VisitFiniteGaussianProjection VisitComplementDensity
open VisitTerminalBPPaddedMomentum (Old New)
open VisitTerminalBetaFullNativeB0Law (X B S)
open RelativeDeBruijn (densityLaw)
open scoped ENNReal ContDiff
noncomputable section
variable {m d : ℕ}

def push (U : Old m d≃ₗᵢ[ℝ]New m d) : (S m d×X d)≃L[ℝ](X d×New m d) :=
  (prodAssoc ℝ (X d) (B m d) (X d)).trans
    ((ContinuousLinearEquiv.refl ℝ (X d)).prodCongr
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (B m d) (X d)).symm.trans U.toContinuousLinearEquiv))

theorem actual (U : Old m d≃ₗᵢ[ℝ]New m d) (Γ : Measure (S m d))
    (g : S m d→ℝ) (hg : ContDiff ℝ 2 g) (pg : ∀z,0<g z) (tg : TameRatio g 1)
    (hl : Γ=densityLaw ((volume : Measure (X d)).prod (volume : Measure (B m d))) g) :
    let E:=push U
    let P:=(Γ.prod (stdGaussian (X d))).map E
    ∃c>0, let f:=fun z : X d×New m d=>c*g (z.1,(U.symm z.2).ofLp.1)*stdDensity (U.symm z.2).ofLp.2
      P=densityLaw ((volume : Measure (X d)).prod (volume : Measure (New m d))) f ∧
      ContDiff ℝ 2 f ∧ (∀z,0<f z) ∧ TameRatio f 1 := by
  intro E P
  let ν:=(volume : Measure (X d)).prod (volume : Measure (B m d))
  let N:=ν.prod (volume : Measure (X d))
  let M:=(volume : Measure (X d)).prod (volume : Measure (New m d))
  let : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : N.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : M.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hG : Γ.prod (stdGaussian (X d))=densityLaw N (pairDensity g) := by
    rw [hl,stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity hg.continuous.measurable.ennreal_ofReal stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ (fun z=>(ENNReal.ofReal_mul (pg z.1).le).symm))
  obtain ⟨c,hc,hpush,tf⟩ := VisitTerminalFirstProjectionLinearTame.linear N M E (pairDensity g)
    (VisitTerminalBetaAppendOldGaussianTame.source (E:=X d) g tg)
  refine ⟨c,hc,?_⟩
  intro f
  have ef : f=fun x=>(pairDensity g (E.symm x))*c := by
    funext z
    change c*g (z.1,(U.symm z.2).ofLp.1)*stdDensity (U.symm z.2).ofLp.2=
      (g (z.1,(U.symm z.2).ofLp.1)*stdDensity (U.symm z.2).ofLp.2)*c
    ring
  rw [ef]
  exact ⟨(congrArg (fun M=>M.map E) hG).trans hpush,
    (((hg.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)).comp E.symm.contDiff).mul contDiff_const,
    fun x=>mul_pos (mul_pos (pg _) (stdDensity_pos _)) hc,tf⟩

end
end ColdStartV13.V0903QuantitativePaddedLaw
#assert_standard_axioms ColdStartV13.V0903QuantitativePaddedLaw.actual
