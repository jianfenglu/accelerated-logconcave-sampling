import ColdStartV13.VisitFullArrayTameDensity
import ColdStartV13.VisitFiniteGaussianMarginalLaw

namespace ColdStartV13.VisitRecoordinateMarginal
open MeasureTheory MeasureTheory.Measure
open ColdStartV13.VisitFiniteGaussianProjection ColdStartV13.VisitFiniteGaussianMarginalLaw
open ColdStartV13.VisitGaussianChartTransport ColdStartV13.VisitJointPhaseDensityPullback
open ColdStartV13.PrefixCoordinates ColdStartV13.RelativeDeBruijn
open scoped ENNReal
noncomputable section

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [MeasurableSpace S] [BorelSpace S]

/-- Normalize the Haar density once under a finite linear coordinate
change. The scalar cannot depend on the observation. -/
theorem recoordinate_density (μ : Measure S) [μ.IsAddHaarMeasure]
    {n : ℕ} (W : S ≃L[ℝ] Vec n) (p : S → ℝ) {k : ℕ}
    (hp : TameRatio p k) (hi : Integrable p μ) :
    ∃ f : Vec n → ℝ, (densityLaw μ p).map W = law f ∧
      TameRatio f k ∧ Integrable f volume := by
  have : IsAddHaarMeasure (μ.map W) := W.isAddHaarMeasure_map μ
  let c := addHaarScalarFactor (μ.map W) (volume : Measure (Vec n))
  have hc : 0 < (c:ℝ) := by
    exact_mod_cast (addHaarScalarFactor_pos_of_isAddHaarMeasure (μ.map W)
      (volume : Measure (Vec n)))
  have hμ : μ.map W = (c:ℝ≥0∞) • volume := isAddLeftInvariant_eq_smul _ _
  let g := p ∘ W.symm
  let f := fun x => (c:ℝ)*g x
  have hg : Continuous g := hp.1.continuous.comp W.symm.continuous
  have hgf : f = fun x => p (W.symm x)*(c:ℝ) := by funext x; exact mul_comm _ _
  have hR (x : Vec n) : 0 ≤ g x := by
    obtain ⟨_,_,L,_,b,_,_,hL,_,_,_,_,hLo,_⟩ := hp
    exact (mul_nonneg hL.le (Real.exp_nonneg _)).trans (hLo (W.symm x))
  have hf : TameRatio f k := by
    rw [hgf]
    let J := W.symm.toContinuousLinearMap
    let A := 1+‖W.toContinuousLinearMap‖
    let E := 1+‖J‖
    have hA : 0 < A := by dsimp [A]; positivity
    have hE : 0 < E := by dsimp [E]; positivity
    have hCo (x : Vec n) : ‖x‖ ≤ A*‖W.symm x‖+0 := by
      rw [add_zero,← W.apply_symm_apply x] at ⊢
      rw [W.symm_apply_apply]
      exact (W.toContinuousLinearMap.le_opNorm (W.symm x)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
    have hUp (x : Vec n) : ‖W.symm x‖ ≤ E*(1+‖x‖) := by
      refine (J.le_opNorm x).trans ?_
      dsimp [E]
      nlinarith only [norm_nonneg J,norm_nonneg x]
    refine tame_chart_pullback hp W.symm (fun _ => (c:ℝ)) W.symm.contDiff contDiff_const
      hA hE (norm_nonneg J) hc hc le_rfl hCo hUp ?_ (fun _ => ⟨le_rfl,le_rfl⟩) ?_
    · intro x
      change ‖fderiv ℝ (J : Vec n → S) x‖ ≤ ‖J‖
      rw [J.hasFDerivAt.fderiv]
    · intro x
      simp
  have hc0 : (c:ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by exact_mod_cast hc.ne')
  have hIg : Integrable g (μ.map W) := by
    refine (integrable_map_measure hg.aestronglyMeasurable W.continuous.measurable.aemeasurable).2 ?_
    convert hi using 1
    funext x
    exact congrArg p (W.symm_apply_apply x)
  rw [hμ] at hIg
  refine ⟨f,?_,hf,((integrable_smul_measure hc0 ENNReal.coe_ne_top).1 hIg).const_mul _⟩
  have hfW : (fun x => ENNReal.ofReal (p x)) = (fun y => ENNReal.ofReal (g y)) ∘ W := by
    funext x
    simp only [Function.comp_apply,g,W.symm_apply_apply]
  unfold densityLaw law
  rw [hfW,map_density_pullback μ W.continuous.measurable hg.measurable.ennreal_ofReal,hμ,
    withDensity_smul_measure,← withDensity_smul _ hg.measurable.ennreal_ofReal]
  congr 1
  funext y
  rw [Pi.smul_apply,smul_eq_mul,show (c:ℝ≥0∞) = ENNReal.ofReal (c:ℝ) by simp,
    ← ENNReal.ofReal_mul hc.le]

/-- Arbitrary finite native coordinates can be reordered so that
the retained observations are the prefix; integrating out the complement
preserves the true probability law and the same polynomial score degree. -/
theorem recoordinate_drop_density (μ : Measure S) [μ.IsAddHaarMeasure]
    {m r : ℕ} (W : S ≃L[ℝ] Vec (m+r)) (p : S → ℝ) {k : ℕ}
    (hp : TameRatio p k) (hi : Integrable p μ) :
    ∃ f : Vec m → ℝ, (densityLaw μ p).map (prefixMap m r ∘ W) = law f ∧
      TameRatio f k ∧ Integrable f volume := by
  obtain ⟨g,hG,hgt,hgi⟩ := recoordinate_density μ W p hp hi
  obtain ⟨hD,hDI⟩ := drop_map_law m r k g hgt hgi
  refine ⟨dropLast m r g,?_,tame_of_dropLast m r k g hgt,hDI⟩
  rw [← Measure.map_map (prefixMap_measurable m r) W.continuous.measurable,hG,hD]

#print axioms recoordinate_density
#print axioms recoordinate_drop_density
end
end ColdStartV13.VisitRecoordinateMarginal
