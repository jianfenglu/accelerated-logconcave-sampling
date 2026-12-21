import ColdStartV13.VisitFullArrayChart
namespace ColdStartV13.VisitFullArrayChart
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitTransportedDensityRatio
open ColdStartV13.RelativeDeBruijn
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem replaceRow_smooth_three (R : X →L[ℝ] E) (e : X → X → X)
    (he : ContDiff ℝ 3 (Function.uncurry e)) : ContDiff ℝ 3 (replaceRow R e) := by
  have hR : ContDiff ℝ 3 (fun z : X×E => R.adjoint z.2) := R.adjoint.contDiff.comp contDiff_snd
  have hf := he.comp (contDiff_fst.prodMk hR)
  exact contDiff_fst.prodMk (contDiff_snd.add (R.contDiff.comp (hf.sub hR)))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem intrinsicRow_third_jets (Q R : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X) (e : X → X ≃ X)
    (he : ContDiff ℝ 3 (fun y : X×X => e y.1 y.2))
    (hi : ContDiff ℝ 3 (fun y : X×X => (e y.1).symm y.2)) :
    let T := intrinsicRow Q R hQ hR e
    ContDiff ℝ 3 T ∧ ContDiff ℝ 3 T.symm := by
  intro T
  have hC := (coordinates Q hQ).toContinuousLinearMap.contDiff (n:=(3:WithTop ℕ∞))
  have hI := (coordinates Q hQ).symm.toContinuousLinearMap.contDiff (n:=(3:WithTop ℕ∞))
  exact ⟨hC.comp ((replaceRow_smooth_three R (fun x => (e x : X → X)) he).comp hI),hC.comp ((replaceRow_smooth_three R (fun x => ((e x).symm : X → X)) hi).comp hI)⟩

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

omit [MeasurableSpace S] [BorelSpace S] in
theorem determinant_C2 : ContDiff ℝ 2 (fun U : S →L[ℝ] S => U.det) := by
  classical
  let b := Module.finBasis ℝ S
  have hm (i j : Fin (Module.finrank ℝ S)) :
      ContDiff ℝ 2 (fun U : S →L[ℝ] S => LinearMap.toMatrix b b U.toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.comp (ContinuousLinearMap.apply ℝ S (b j)).contDiff
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
  exact ContDiff.sum (fun σ _ => (contDiff_prod (fun j _ => hm (σ j) j)).const_smul _)

theorem positive_C2_density_of_chart (μ : Measure S) [μ.IsAddHaarMeasure] (e : S ≃ S)
    (he : ContDiff ℝ 3 e) (hi : ContDiff ℝ 3 e.symm) (f : S → ℝ)
    (hF : ContDiff ℝ 2 f) (hP : ∀ x, 0 < f x) :
    let g := fun y => |(fderiv ℝ e.symm y).det| * f (e.symm y)
    (densityLaw μ f).map e = densityLaw μ g ∧ ContDiff ℝ 2 g ∧ (∀ y, 0<g y) := by
  intro g
  let T : S ≃ᵐ S := {
    toEquiv := e.symm
    measurable_toFun := hi.continuous.measurable
    measurable_invFun := he.continuous.measurable }
  have hD := hi.fderiv_right (m:=2) (by norm_num)
  have hdet : ContDiff ℝ 2 (fun y => (fderiv ℝ e.symm y).det) := determinant_C2.comp hD
  have hn (y : S) : (fderiv ℝ e.symm y).det ≠ 0 := by
    let A := fderiv ℝ e (e.symm y)
    let B := fderiv ℝ e.symm y
    have h : HasFDerivAt (_root_.id : S→S) (A.comp B) y :=
      (((he.differentiable (by norm_num) _).hasFDerivAt.comp y
        (hi.differentiable (by norm_num) y).hasFDerivAt)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => (e.apply_symm_apply t).symm)
    have heq := h.unique (hasFDerivAt_id y)
    have hd : A.toLinearMap.det * B.toLinearMap.det = 1 := by
      rw [← LinearMap.det_comp]
      change (A.comp B).toLinearMap.det = _
      rw [heq]
      exact LinearMap.det_id
    exact fun hb => by change B.toLinearMap.det = 0 at hb; rw [hb,mul_zero] at hd; exact zero_ne_one hd
  have ha : ContDiff ℝ 2 (fun y => |(fderiv ℝ e.symm y).det|) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    rcases lt_or_gt_of_ne (hn y) with h | h
    · apply hdet.neg.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hdet.continuous.continuousAt (Iio_mem_nhds h)] with t ht
      exact abs_of_neg ht
    · apply hdet.contDiffAt.congr_of_eventuallyEq
      filter_upwards [hdet.continuous.continuousAt (Ioi_mem_nhds h)] with t ht
      exact abs_of_pos ht
  exact ⟨actual_density_map_inverse_chart μ T _ (fun y => (hi.differentiable (by norm_num) y).hasFDerivAt)
    ha.continuous.measurable f hF.continuous.measurable,ha.mul (hF.comp (hi.of_le (by norm_num))),
    fun y => mul_pos (abs_pos.mpr (hn y)) (hP _)⟩

end
end ColdStartV13.VisitFullArrayChart
#print axioms ColdStartV13.VisitFullArrayChart.positive_C2_density_of_chart
#print axioms ColdStartV13.VisitFullArrayChart.intrinsicRow_third_jets
