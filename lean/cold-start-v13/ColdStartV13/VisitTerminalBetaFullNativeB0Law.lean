import ColdStartV13.VisitTerminalBPPaddedMomentum
import ColdStartV13.VisitTerminalBetaAppendOldGaussianTame
import ColdStartV13.VisitTerminalFirstProjectionLinearTame

namespace ColdStartV13.VisitTerminalBetaFullNativeB0Law
open MeasureTheory ProbabilityTheory ContinuousLinearEquiv WithLp
open ColdStartV13.RelativeDeBruijn (densityLaw)
open ColdStartV13.VisitFiniteGaussianProjection (TameRatio)
open ColdStartV13.VisitComplementDensity (pairDensity stdDensity_contDiff stdGaussian_eq_densityLaw)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalBPPaddedMomentum (Old New)
open scoped ENNReal
noncomputable section

abbrev X (d:ℕ) := vec (Fin d)
abbrev B (m d:ℕ) := vec (Fin (m+1)×Fin d)
abbrev S (m d:ℕ) := X d×B m d

/-- Literal native original array and standard G₀, with that actual
Gaussian inserted at the sole padded none label, not a new tape. -/
def pack (m d : ℕ) : (S m d×X d)≃L[ℝ](X d×New m d) :=
  (prodAssoc ℝ (X d) (B m d) (X d)).trans
    ((ContinuousLinearEquiv.refl ℝ (X d)).prodCongr
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (B m d) (X d)).symm.trans
        (VisitTerminalBPPaddedMomentum.pack m d).toContinuousLinearEquiv))

/-- The actual old terminal-law plus independent original G₀ has a
positive C² Tame density in full padded coordinates. This
keeps Y and every old A′,S axis and attaches the exact fresh G₀. -/
theorem actual {m d : ℕ} (ν : Measure (S m d)) [ν.IsAddHaarMeasure]
    (μ : Measure (S m d)) (f : S m d→ℝ) (hμ : μ=densityLaw ν f) (hf : ContDiff ℝ 2 f)
    (hpos : ∀x,0<f x) (ht : TameRatio f 1) :
    let P := pack m d
    let μ₀ := (μ.prod (stdGaussian (X d))).map P
    (∀ x,(P x).1=x.1.1 ∧
      ∀ i j,(P x).2 (i,j)=i.elim (x.2 j) (fun u=>x.1.2 (u,j))) ∧
    ∃ q : X d×New m d→ℝ,
      μ₀=densityLaw ((volume : Measure (X d)).prod volume) q ∧
      ContDiff ℝ 2 q ∧ (∀x,0<q x) ∧ TameRatio q 1 := by
  intro P μ₀
  let n := ν.prod (volume : Measure (X d))
  let n' := (volume : Measure (X d)).prod (volume : Measure (New m d))
  let : n.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ν (volume : Measure (X d))
  let : n'.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure (X d)) (volume : Measure (New m d))
  have hOld : μ.prod (stdGaussian (X d))=densityLaw n (pairDensity f) := by
    rw [hμ,stdGaussian_eq_densityLaw]
    unfold densityLaw
    rw [prod_withDensity hf.continuous.measurable.ennreal_ofReal
      stdDensity_contDiff.continuous.measurable.ennreal_ofReal]
    exact withDensity_congr_ae (ae_of_all _ (fun z=>(ENNReal.ofReal_mul (hpos z.1).le).symm))
  obtain ⟨c,hc,hLaw,hT⟩ := VisitTerminalFirstProjectionLinearTame.linear n n' P
    (pairDensity f) (VisitTerminalBetaAppendOldGaussianTame.source (E:=X d) f ht)
  let q := fun x : X d×New m d=>pairDensity f (P.symm x)*c
  have hq : ContDiff ℝ 2 q := (((hf.comp contDiff_fst).mul (stdDensity_contDiff.comp contDiff_snd)).comp
    P.symm.contDiff).mul contDiff_const
  have hq₀ (x : X d×New m d) : 0<q x := mul_pos
    (mul_pos (hpos _) (VisitComplementDensity.stdDensity_pos _)) hc
  refine ⟨fun x=>⟨rfl,fun i j=>?_⟩,q,?_ ,hq,hq₀,hT⟩
  · exact VisitTerminalBPPaddedMomentum.input (x.1.2,x.2) i j
  · change (μ.prod (stdGaussian (X d))).map P=densityLaw n' q
    rw [hOld]
    exact hLaw

end
end ColdStartV13.VisitTerminalBetaFullNativeB0Law
#print axioms ColdStartV13.VisitTerminalBetaFullNativeB0Law.actual
