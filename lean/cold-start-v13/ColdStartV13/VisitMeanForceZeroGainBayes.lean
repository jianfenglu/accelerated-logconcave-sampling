import ColdStartV13.GaussianObservation
import ColdStartV13.HeatLawSemigroup
import ColdStartV13.BoundedBackwardHeat
import ColdStartV13.VisitRawLogPrice

namespace ColdStartV13.VisitMeanForceZeroGainBayes
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.HeatEquation ColdStartV13.HeatTail ColdStartV13.HeatLawSemigroup ColdStartV13.HeatEndpoint
open ColdStartV13.VisitRawLogPrice ColdStartV13.BoundedBackwardHeat
open ColdStartV13.GaussianObservation
open private normalizer_pos prefactor_pos from ColdStartV13.HeatEquation
open scoped ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Exact pointwise heat-density semigroup, by the already proved measure
semigroup plus uniqueness of the two continuous Haar densities. -/
theorem heat_density_add (ρ : Measure E) [IsProbabilityMeasure ρ] {u v : ℝ}
    (hu : 0<u) (hv : 0<v) :
    density (heatLaw ρ u) v=density ρ (u+v) := by
  let p := heatLaw ρ u
  let : IsProbabilityMeasure p := isProbabilityMeasure_heatLaw ρ u
  have hL : heatLaw p v=heatLaw ρ (u+v) := heatLaw_add ρ hu.le hv.le
  have hD₀ := gaussian_density_contDiff_pos p hv
  have hD₁ := gaussian_density_contDiff_pos ρ (add_pos hu hv)
  exact density_unique (volume : Measure E) (density p v) (density ρ (u+v))
    hD₀.1.continuous hD₁.1.continuous (fun y=>(hD₀.2 y).le) (fun y=>(hD₁.2 y).le)
    ((heatLaw_eq_densityLaw p hv).symm.trans (hL.trans (heatLaw_eq_densityLaw ρ (add_pos hu hv))))

private theorem map_weighted {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (p : Measure α) (F : α→β) (hF : Measurable F)
    (D : β→ℝ≥0∞) (hD : Measurable D) :
    (p.withDensity (D ∘ F)).map F = (p.map F).withDensity D := by
  ext S hS
  rw [Measure.map_apply hF hS,withDensity_apply _ (hF hS),withDensity_apply _ hS,
    setLIntegral_map hS hD hF]
  rfl

private theorem gaussian_center (x : E) {b : ℝ} (hb : 0<b) :
    (stdGaussian E).map (fun z=>x+b • z) =
      (volume : Measure E).withDensity (fun y=>ENNReal.ofReal (prefactor E (b^2)*weight (b^2) x y)) := by
  have hMap : (stdGaussian E).map (fun z=>x+b • z)=heatLaw (Measure.dirac x) (b^2) := by
    unfold heatLaw
    rw [Measure.dirac_prod,Measure.map_map (by fun_prop) measurable_prodMk_left,Real.sqrt_sq hb.le]
    rfl
  rw [hMap,heatLaw_eq_densityLaw _ (sq_pos_of_pos hb)]
  change (volume : Measure E).withDensity (fun y=>ENNReal.ofReal (density (Measure.dirac x) (b^2) y))=_
  congr 1
  funext y
  rw [density_dirac_heat]
  simp only [weight,norm_sub_rev x]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem posterior_density (ρ : Measure E) (x : E) {v : ℝ} (hv : 0<v) :
    posterior ρ v x =
      ρ.withDensity (fun y=>ENNReal.ofReal (weight v x y/normalizer ρ v x)) := by
  have h : posterior ρ v x = ColdStartV13.GaussianConvolution.posterior ρ (Real.sqrt v) x := by
    unfold posterior ColdStartV13.GaussianConvolution.posterior
    rw [Real.sq_sqrt hv.le]
  rw [h]
  change ρ.withDensity (ColdStartV13.GaussianPosterior.posteriorDensity ρ (Real.sqrt v) x)=_
  congr 1
  funext y
  simp only [ColdStartV13.GaussianPosterior.posteriorDensity,
    ColdStartV13.GaussianPosterior.normalizer,ColdStartV13.GaussianPosterior.weight,
    normalizer,weight,Real.sq_sqrt hv.le]

/-- Under the actual zero-gain old center, the exact *new center* has
the displayed smaller-heat prior posterior, not merely the same latent
posterior after another mixing operation. This is the physical scalar
channel with squared gain g² and new radius r s. -/
theorem center_marginal (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E)
    {r g s : ℝ} (hr : 0<r) (hg : 0<g) (hs : 0<s) (h₁ : s^2+g^2=1) :
    ((linearObservationJoint ρ x r g s).fst.map (shiftedCenter x r g)) =
      posterior (heatLaw ρ ((r*s)^2)) ((r*g)^2) x := by
  let u := (r*s)^2
  let v := (r*g)^2
  let p := heatLaw ρ u
  let : IsProbabilityMeasure p := isProbabilityMeasure_heatLaw ρ u
  let F := shiftedCenter x r g
  let D := fun y=>ENNReal.ofReal (density ρ u y/density ρ (r^2) x)
  have hu : 0<u := sq_pos_of_pos (mul_pos hr hs)
  have hv : 0<v := sq_pos_of_pos (mul_pos hr hg)
  have huv : u+v=r^2 := by dsimp [u,v]; rw [mul_pow,mul_pow,←mul_add,h₁,mul_one]
  have hF : Measurable F := by unfold F shiftedCenter; fun_prop
  have hD : Measurable D :=
    (((gaussian_density_contDiff_pos ρ hu).1.continuous.measurable).div_const _).ennreal_ofReal
  have hW : Measurable (fun y=>ENNReal.ofReal (prefactor E v*weight v x y)) := by
    unfold weight
    fun_prop
  have hX : Measurable (fun y=>ENNReal.ofReal (weight v x y/normalizer p v x)) := by
    unfold weight
    fun_prop
  have hP : Measurable (fun y=>ENNReal.ofReal (density ρ u y)) :=
    ((gaussian_density_contDiff_pos ρ hu).1.continuous.measurable).ennreal_ofReal
  have hL : likelihoodRatio ρ x r g s = D ∘ F := rfl
  have hγ : (stdGaussian E).map F =
      (volume : Measure E).withDensity (fun y=>ENNReal.ofReal (prefactor E v*weight v x y)) :=
    gaussian_center x (mul_pos hr hg)
  change ((linearObservationJoint ρ x r g s).fst.map F)=posterior p v x
  rw [linearObservation_marginal ρ x g hr hs h₁,hL,map_weighted _ F hF D hD,hγ,
    ←withDensity_mul _ hW hD,posterior_density p x hv]
  have hp : p=(volume : Measure E).withDensity (fun y=>ENNReal.ofReal (density ρ u y)) :=
    heatLaw_eq_densityLaw ρ hu
  have hpD : p.withDensity (fun y=>ENNReal.ofReal (weight v x y/normalizer p v x)) =
      ((volume : Measure E).withDensity (fun y=>ENNReal.ofReal (density ρ u y))).withDensity
        (fun y=>ENNReal.ofReal (weight v x y/normalizer p v x)) :=
    congrArg (fun m : Measure E=>m.withDensity (fun y=>ENNReal.ofReal (weight v x y/normalizer p v x))) hp
  rw [hpD,←withDensity_mul _ hP hX]
  congr 1
  funext y
  have hPref : 0<prefactor E v := prefactor_pos hv
  have hEq : density ρ (r^2) x=prefactor E v*normalizer p v x := by
    rw [←huv,←heat_density_add ρ hu hv]
    rfl
  dsimp only [D,Pi.mul_apply]
  have hn : 0≤weight v x y := by unfold weight; positivity
  rw [←ENNReal.ofReal_mul (mul_nonneg hPref.le hn),
    ←ENNReal.ofReal_mul ((gaussian_density_contDiff_pos ρ hu).2 y).le]
  congr 1
  rw [hEq]
  calc
    _ = density ρ u y*((prefactor E v*weight v x y)/(prefactor E v*normalizer p v x)) := by ring
    _ = _ := by rw [mul_div_mul_left _ _ hPref.ne']

/-- Same marginal in the physical Gaussian blend coordinates. The
literal nonzero center move is the old posterior plus the independent
normal tape, with coefficients before any quadrature approximations. -/
theorem physical_blend (ρ : Measure E) [IsProbabilityMeasure ρ] (x : E)
    {r g s : ℝ} (hr : 0<r) (hg : 0<g) (hs : 0<s) (h₁ : s^2+g^2=1) :
    ((ColdStartV13.GaussianConvolution.posterior ρ r x).prod (stdGaussian E)).map
      (fun z : E×E=>(1-g^2) • x+g^2 • z.1+(r*g*s) • z.2)=
      posterior (heatLaw ρ ((r*s)^2)) ((r*g)^2) x := by
  rw [←center_marginal ρ x hr hg hs h₁,Measure.fst,
    Measure.map_map (by unfold shiftedCenter; fun_prop) measurable_fst]
  unfold linearObservationJoint
  rw [Measure.map_map (by unfold shiftedCenter; fun_prop)
    (by unfold channelMean; fun_prop)]
  congr 1
  funext z
  have h : (r*g)*(g/r)=g^2 := by field_simp [hr.ne']
  change (1-g^2) • x+g^2 • z.1+(r*g*s) • z.2 =
    x+(r*g) • ((g/r) • (z.1-x)+s • z.2)
  rw [smul_add,smul_smul,smul_smul,h,smul_sub,sub_smul,one_smul]
  abel

#print axioms heat_density_add
#print axioms center_marginal
#print axioms physical_blend
end
end ColdStartV13.VisitMeanForceZeroGainBayes
