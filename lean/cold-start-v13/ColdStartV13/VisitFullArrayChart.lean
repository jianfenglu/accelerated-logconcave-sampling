import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitTransportedDensityRatio
namespace ColdStartV13.VisitFullArrayChart
open Set MeasureTheory ProbabilityTheory WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitJointPhaseWhite ColdStartV13.VisitTransportedDensityRatio
open ColdStartV13.RelativeDeBruijn
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

def coordinates (Q : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X) :
    (X×E) ≃L[ℝ] (Joint X × Complement Q) :=
  ((ContinuousLinearEquiv.refl ℝ X).prodCongr
    ((readCompIsometry Q hQ).toContinuousLinearEquiv.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ X (Complement Q)))).trans
    ((ContinuousLinearEquiv.prodAssoc ℝ X X (Complement Q)).symm.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℝ X X).symm.prodCongr
        (ContinuousLinearEquiv.refl ℝ (Complement Q))))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem coordinates_apply (Q : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (x : X) (y : E) : coordinates Q hQ (x,y) = (WithLp.toLp 2 (x,Q.adjoint y),remComp Q hQ y) := rfl

def replaceRow (R : X →L[ℝ] E) (e : X → X → X) (z : X×E) : X×E :=
  (z.1,z.2+R (e z.1 (R.adjoint z.2)-R.adjoint z.2))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem read_replaceRow (R : X →L[ℝ] E) (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X)
    (e : X → X → X) (z : X×E) : R.adjoint (replaceRow R e z).2 = e z.1 (R.adjoint z.2) := by
  have h (y : X) : R.adjoint (R y) = y := congrArg (fun T : X →L[ℝ] X => T y) hR
  simp [replaceRow,map_add,h]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem replaceRow_comp_inverse (R : X →L[ℝ] E) (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X)
    (e g : X → X → X) (he : ∀ x z, g x (e x z) = z) (z : X×E) :
    replaceRow R g (replaceRow R e z) = z := by
  apply Prod.ext
  · rfl
  · change (z.2+R (e z.1 (R.adjoint z.2)-R.adjoint z.2)) +
      R (g z.1 (R.adjoint (replaceRow R e z).2)-R.adjoint (replaceRow R e z).2) = z.2
    rw [read_replaceRow R hR,he]
    simp only [map_sub]
    abel

def rowEquiv (R : X →L[ℝ] E) (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X) (e : X → X ≃ X) :
    X×E ≃ X×E where
  toFun := replaceRow R (fun x => e x)
  invFun := replaceRow R (fun x => (e x).symm)
  left_inv := replaceRow_comp_inverse R hR _ _ (fun x => (e x).symm_apply_apply)
  right_inv := replaceRow_comp_inverse R hR _ _ (fun x => (e x).apply_symm_apply)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem replaceRow_smooth (R : X →L[ℝ] E) (e : X → X → X)
    (he : ContDiff ℝ 2 (Function.uncurry e)) : ContDiff ℝ 2 (replaceRow R e) := by
  have hR : ContDiff ℝ 2 (fun z : X×E => R.adjoint z.2) := R.adjoint.contDiff.comp contDiff_snd
  have hf := he.comp (contDiff_fst.prodMk hR)
  exact contDiff_fst.prodMk (contDiff_snd.add (R.contDiff.comp (hf.sub hR)))

def intrinsicRow (Q R : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X) (e : X → X ≃ X) :
    Joint X × Complement Q ≃ Joint X × Complement Q :=
  (coordinates Q hQ).symm.toEquiv.trans ((rowEquiv R hR e).trans (coordinates Q hQ).toEquiv)

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E] in
theorem intrinsicRow_jets (Q R : X →L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (hR : R.adjoint.comp R = ContinuousLinearMap.id ℝ X) (e : X → X ≃ X)
    (he : ContDiff ℝ 2 (fun y : X×X => e y.1 y.2))
    (hi : ContDiff ℝ 2 (fun y : X×X => (e y.1).symm y.2)) :
    let T := intrinsicRow Q R hQ hR e
    ContDiff ℝ 2 T ∧ ContDiff ℝ 2 T.symm := by
  intro T
  have hC := (coordinates Q hQ).toContinuousLinearMap.contDiff (n:=(2:WithTop ℕ∞))
  have hI := (coordinates Q hQ).symm.toContinuousLinearMap.contDiff (n:=(2:WithTop ℕ∞))
  exact ⟨hC.comp ((replaceRow_smooth R (fun x => (e x : X → X)) he).comp hI),hC.comp ((replaceRow_smooth R (fun x => ((e x).symm : X → X)) hi).comp hI)⟩

variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [MeasurableSpace S] [BorelSpace S]

omit [MeasurableSpace S] [BorelSpace S] in
theorem determinant_C1 : ContDiff ℝ 1 (fun U : S →L[ℝ] S => U.det) := by
  classical
  let b := Module.finBasis ℝ S
  have hm (i j : Fin (Module.finrank ℝ S)) :
      ContDiff ℝ 1 (fun U : S →L[ℝ] S => LinearMap.toMatrix b b U.toLinearMap i j) := by
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord i).toContinuousLinearMap.contDiff.comp (ContinuousLinearMap.apply ℝ S (b j)).contDiff
  simp only [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b, Matrix.det_apply]
  exact ContDiff.sum (fun σ _ => (contDiff_prod (fun j _ => hm (σ j) j)).const_smul _)

theorem positive_density_of_chart (μ : Measure S) [μ.IsAddHaarMeasure] (e : S ≃ S)
    (he : ContDiff ℝ 2 e) (hi : ContDiff ℝ 2 e.symm) (f : S → ℝ)
    (hF : ContDiff ℝ 1 f) (hP : ∀ x, 0 < f x) :
    let g := fun y => |(fderiv ℝ e.symm y).det| * f (e.symm y)
    (densityLaw μ f).map e = densityLaw μ g ∧ ContDiff ℝ 1 g ∧ (∀ y, 0<g y) := by
  intro g
  let T : S ≃ᵐ S := {
    toEquiv := e.symm
    measurable_toFun := hi.continuous.measurable
    measurable_invFun := he.continuous.measurable }
  have hD := hi.fderiv_right (m:=1) (by norm_num)
  have hdet : ContDiff ℝ 1 (fun y => (fderiv ℝ e.symm y).det) := determinant_C1.comp hD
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
  have ha : ContDiff ℝ 1 (fun y => |(fderiv ℝ e.symm y).det|) := by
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
#print axioms ColdStartV13.VisitFullArrayChart.positive_density_of_chart
#print axioms ColdStartV13.VisitFullArrayChart.intrinsicRow_jets
