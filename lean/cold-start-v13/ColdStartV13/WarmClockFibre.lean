import ColdStartV13.ClockWeightedDivergence
import ColdStartV13.LocalZeroGainRN
import ColdStartV13.LocalZeroGainLag

/-! One conditioned warmed local block. The physical readout has a fixed
contribution y₀ from all other coordinates and coefficient g/β on G;
W has zero coefficient. The law is the actual normalized likelihood tilt
of the standard product reference, and p_A is exactly its relative
fibre score, not a separately chosen field. -/
namespace ColdStartV13.WarmClockFibre
open Set MeasureTheory ProbabilityTheory
open ColdStartV13.ClockWeightedDivergence ColdStartV13.LocalZeroGainRN ColdStartV13.LocalZeroGainLag
open ColdStartV13.ExactLMCMixing ColdStartV13.EntropyJacobian ColdStartV13.GibbsCurvature
open scoped ContDiff ENNReal NNReal

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def base (E : Type*) [MeasureSpace E] : Measure (E×E) :=
  (volume : Measure E).prod (volume : Measure E)

def gainRead (v₀ : E) (c : ℝ) (a : E×E) : E := v₀+c • a.2

def warmPotential (ell : E→ℝ) (v₀ : E) (c : ℝ) (a : E×E) : ℝ :=
  referencePotential a - ell (gainRead v₀ c a)

def warm (ell : E→ℝ) (v₀ : E) (c : ℝ) : Measure (E×E) :=
  (reference E).tilted (fun a => ell (gainRead v₀ c a))

def relativeScore (ell : E→ℝ) (v₀ : E) (c : ℝ) (a : E×E) : (E×E)→L[ℝ]ℝ :=
  c • (fderiv ℝ ell (gainRead v₀ c a)).comp (ContinuousLinearMap.snd ℝ E E)

theorem reference_Gibbs_product :
    let m := base E
    Integrable (fun a : E×E => Real.exp (-referencePotential a)) m ∧
    reference E = law m referencePotential := by
  intro m
  let q := quadratic (E:=E) 1
  let g := fun z => Real.exp (-q z)
  have hg : Integrable g (volume : Measure E) := quadratic_integrable (E:=E) one_pos
  have he (z : E×E) : Real.exp (-referencePotential z) = g z.1*g z.2 := by
    unfold referencePotential g q
    rw [neg_add,Real.exp_add]
  refine ⟨(hg.mul_prod hg).congr (Filter.Eventually.of_forall fun z => (he z).symm),?_⟩
  have hγ : stdGaussian E = (volume : Measure E).tilted (fun z => -q z) :=
    gaussian_eq_gibbs_quadratic (E:=E)
  have hgM : Measurable g := by unfold g q quadratic; fun_prop
  have hm : (∫ z : E×E, Real.exp (-referencePotential z) ∂m) =
      (∫ x, g x ∂(volume : Measure E))*(∫ x, g x ∂(volume : Measure E)) := by
    simp_rw [he]
    exact integral_prod_mul g g
  have hP (z : E) : 0 ≤ g z/(∫ x,g x ∂(volume:Measure E)) :=
    div_nonneg (Real.exp_nonneg _) (integral_nonneg fun _ => Real.exp_nonneg _)
  unfold reference law
  rw [hγ, Measure.tilted, Measure.tilted,prod_withDensity (hgM.div_const _).ennreal_ofReal
    (hgM.div_const _).ennreal_ofReal]
  change m.withDensity _ = m.withDensity _
  congr 1
  funext z
  rw [← ENNReal.ofReal_mul (hP z.1),hm,he,mul_div_mul_comm]

/-- Source normalized fibre density and its finite Gibbs partition. It
applies directly to the actual log likelihood ℓ of the retained readout
against its standard Gaussian reference. -/
theorem warm_Gibbs_product (ell : E→ℝ) (v₀ : E) (c : ℝ)
    (hZ : Integrable (fun a => Real.exp (ell (gainRead v₀ c a))) (reference E)) :
    warm ell v₀ c = law (base E) (warmPotential ell v₀ c) ∧
      Integrable (fun a => Real.exp (-warmPotential ell v₀ c a)) (base E) := by
  obtain ⟨hU,hQ⟩ := reference_Gibbs_product (E:=E)
  have he : (fun a : E×E => -warmPotential ell v₀ c a) =
      (fun a => -referencePotential a)+(fun a => ell (gainRead v₀ c a)) := by
    funext z
    unfold warmPotential
    change -(referencePotential z-ell (gainRead v₀ c z)) = -referencePotential z+ell (gainRead v₀ c z)
    ring
  have hi := (integrable_tilted_iff hU _).mp (hQ ▸ hZ)
  refine ⟨?_,?_⟩
  · rw [warm,hQ,law,tilted_tilted hU,← he]
    rfl
  · refine hi.congr (Filter.Eventually.of_forall fun z => ?_)
    change Real.exp (-referencePotential z)*Real.exp (ell (gainRead v₀ c z)) = _
    rw [← Real.exp_add]
    congr 1
    exact (congrFun he z).symm

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem warmPotential_hasFDerivAt (ell : E→ℝ) (v₀ : E) (c : ℝ) (z : E×E)
    (hEll : DifferentiableAt ℝ ell (gainRead v₀ c z)) :
    HasFDerivAt (warmPotential ell v₀ c) (referenceCovector z-relativeScore ell v₀ c z) z := by
  have hRead : HasFDerivAt (gainRead v₀ c) (c • ContinuousLinearMap.snd ℝ E E) z :=
    ((ContinuousLinearMap.snd ℝ E E).hasFDerivAt.const_smul c).const_add v₀
  have h := (refPotential_derivative z).sub (hEll.hasFDerivAt.comp z hRead)
  change HasFDerivAt (warmPotential ell v₀ c) _ z at h
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro y
  simp only [sub_apply,relativeScore,ContinuousLinearMap.comp_apply,smul_apply,map_smul]

omit [CompleteSpace E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If the retained score is βzβ on the readout, a local coefficient
c=g/β produces precisely p_A=(0,gzβ), including its sign. -/
theorem physical_relative_score (ell : E→ℝ) (v₀ : E) {β g : ℝ} (hβ : β≠0)
    (z : E×E) (zβ : E)
    (hScore : fderiv ℝ ell (gainRead v₀ (g/β) z) = β • innerSL ℝ zβ) :
    relativeScore ell v₀ (g/β) z = (g • innerSL ℝ zβ).comp (ContinuousLinearMap.snd ℝ E E) := by
  apply ContinuousLinearMap.ext
  intro a
  rw [relativeScore,hScore]
  simp only [smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,← mul_assoc,
    div_mul_cancel₀ g hβ]

end
end ColdStartV13.WarmClockFibre
