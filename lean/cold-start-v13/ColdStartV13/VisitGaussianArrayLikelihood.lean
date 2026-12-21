import ColdStartV13.VisitComplementDensity
import ColdStartV13.VisitFullArrayChart
import ColdStartV13.VisitTransportedDensityRatio
namespace ColdStartV13.VisitGaussianArrayLikelihood
open MeasureTheory ProbabilityTheory InnerProductSpace WithLp
open ColdStartV13.VisitComplementCoordinates ColdStartV13.VisitComplementDensity
open ColdStartV13.VisitFullArrayChart ColdStartV13.VisitJointPhaseWhite
open ColdStartV13.VisitJointPhaseDensityPullback ColdStartV13.RelativeDeBruijn
open scoped ENNReal RealInnerProductSpace
noncomputable section
variable {X E : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace X] [BorelSpace X] [MeasurableSpace E] [BorelSpace E]

theorem gaussian_pair_to_L2 :
    ((stdGaussian X).prod (stdGaussian E)).map (WithLp.toLp 2) = stdGaussian (WithLp 2 (X×E)) := by
  let : CompleteSpace (WithLp 2 (X×E)) := FiniteDimensional.complete ℝ (WithLp 2 (X×E))
  let μ := ((stdGaussian X).prod (stdGaussian E)).map (WithLp.toLp 2)
  have hm : Measurable (WithLp.toLp 2 : X×E → WithLp 2 (X×E)) := WithLp.measurable_toLp 2 _
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_stdGaussian, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp only [WithLp.prod_inner_apply, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun z : X => Complex.exp (↑⟪z,t.ofLp.1⟫_ℝ * Complex.I))
    (fun z : E => Complex.exp (↑⟪z,t.ofLp.2⟫_ℝ * Complex.I))]
  rw [← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  have hNorm : (‖t‖ : ℂ)^2 = (‖t.ofLp.1‖ : ℂ)^2 + (‖t.ofLp.2‖ : ℂ)^2 := by
    exact_mod_cast (WithLp.prod_norm_sq_eq_of_L2 t)
  rw [hNorm]
  congr 1
  ring
theorem gaussian_read_kernel (Q : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X) :
    (stdGaussian E).map (readComp Q hQ) = (stdGaussian X).prod (stdGaussian (Complement Q)) := by
  let C := readCompIsometry Q hQ
  have hC := stdGaussian_map C
  have hG := gaussian_pair_to_L2 (X:=X) (E:=Complement Q)
  have hOut := congrArg (Measure.map (WithLp.ofLp : WithLp 2 (X×Complement Q) → X×Complement Q))
    (hC.trans hG.symm)
  rw [Measure.map_map (WithLp.measurable_ofLp _ _) C.continuous.measurable,
    Measure.map_map (WithLp.measurable_ofLp _ _) (WithLp.measurable_toLp _ _)] at hOut
  change (stdGaussian E).map (readComp Q hQ) = ((stdGaussian X).prod (stdGaussian (Complement Q))).map id at hOut
  simpa only [Measure.map_id] using hOut

theorem gaussian_native_chart_law (Q : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X) :
    ((stdGaussian X).prod (stdGaussian E)).map (coordinates Q hQ) =
      (stdGaussian (Joint X)).prod (stdGaussian (Complement Q)) := by
  let γ := stdGaussian X
  let C := stdGaussian (Complement Q)
  let W := readComp Q hQ
  have hw : Measurable W := Q.adjoint.continuous.measurable.prodMk (remComp Q hQ).continuous.measurable
  let h1 := Measure.map_prod_map γ (stdGaussian E) (measurable_id : Measurable (id : X→X)) hw
  rw [Measure.map_id, gaussian_read_kernel Q hQ] at h1
  have h2 := (measurePreserving_prodAssoc γ γ C).symm.map_eq
  let h3 := Measure.map_prod_map (γ.prod γ) C (WithLp.measurable_toLp 2 (X×X))
    (measurable_id : Measurable (id : Complement Q → Complement Q))
  rw [Measure.map_id, stdGaussian_product_toL2] at h3
  let E₂ := (MeasurableEquiv.prodAssoc : (X×X)×Complement Q ≃ᵐ X×X×Complement Q).symm
  let A := Prod.map (id : X→X) W
  let B := Prod.map (WithLp.toLp 2 : X×X→Joint X) (id : Complement Q → Complement Q)
  have he : ⇑(coordinates Q hQ) = B ∘ E₂ ∘ A := rfl
  rw [he,← Measure.map_map ((WithLp.measurable_toLp _ _).prodMap measurable_id)
    (E₂.measurable.comp (measurable_id.prodMap hw)),← Measure.map_map E₂.measurable (measurable_id.prodMap hw)]
  change (((γ.prod (stdGaussian E)).map A).map E₂).map B = _
  rw [← h1,h2,← h3]

theorem volume_relative_gaussian (f : X→ℝ) (hf : Measurable f) :
    densityLaw volume f = densityLaw (stdGaussian X) (fun z => f z/stdDensity z) := by
  rw [stdGaussian_eq_densityLaw]
  unfold densityLaw
  let a := fun z : X => ENNReal.ofReal (stdDensity z)
  let b := fun z : X => ENNReal.ofReal (f z / stdDensity z)
  have ha : Measurable a := stdDensity_contDiff.continuous.measurable.ennreal_ofReal
  have hb : Measurable b := (show Measurable (fun z : X => f z / stdDensity z) from hf.div stdDensity_contDiff.continuous.measurable).ennreal_ofReal
  change _ = ((volume : Measure X).withDensity a).withDensity b
  rw [← withDensity_mul _ ha hb]
  congr 1
  funext z
  simp only [Pi.mul_apply,a,b]
  rw [← ENNReal.ofReal_mul (stdDensity_pos z).le]
  congr 1
  field_simp [(stdDensity_pos z).ne']

/-- The actual observed phase × Gaussian-complement law has one fixed
ambient Gaussian reference. The moving column only enters its read function;
no arbitrary choice of bases in the changing complement. -/
theorem raw_gaussian_likelihood (Q : X→L[ℝ] E) (hQ : Q.adjoint.comp Q = ContinuousLinearMap.id ℝ X)
    (m : Measure (X×E)) (f : Joint X→ℝ) (hf : Measurable f)
    (hLaw : m.map (coordinates Q hQ) = (densityLaw volume f).prod (stdGaussian (Complement Q))) :
    m = densityLaw ((stdGaussian X).prod (stdGaussian E))
      (fun z => f (WithLp.toLp 2 (z.1,Q.adjoint z.2)) / stdDensity (WithLp.toLp 2 (z.1,Q.adjoint z.2))) := by
  let B := coordinates Q hQ
  let like := fun z : Joint X×Complement Q => f z.1/stdDensity z.1
  have hm : Measurable like := (hf.div stdDensity_contDiff.continuous.measurable).comp measurable_fst
  apply B.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  change m.map B = (densityLaw _ _).map B
  rw [hLaw, volume_relative_gaussian f hf]
  change (densityLaw (stdGaussian (Joint X)) (fun z => f z/stdDensity z)).prod
    (stdGaussian (Complement Q)) =
    (densityLaw ((stdGaussian X).prod (stdGaussian E)) (like ∘ B)).map B
  unfold densityLaw
  have hk : Measurable (fun z : Joint X => f z / stdDensity z) := hf.div stdDensity_contDiff.continuous.measurable
  rw [prod_withDensity_left hk.ennreal_ofReal]
  rw [show (fun x => ENNReal.ofReal ((like ∘ B) x)) = (fun y => ENNReal.ofReal (like y)) ∘ B from rfl,
    map_density_pullback _ B.continuous.measurable hm.ennreal_ofReal,gaussian_native_chart_law]
end
end ColdStartV13.VisitGaussianArrayLikelihood
#print axioms ColdStartV13.VisitGaussianArrayLikelihood.raw_gaussian_likelihood
