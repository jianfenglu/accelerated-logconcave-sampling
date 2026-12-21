import ColdStartV13.VisitCoefficientArrayCurvature
import ColdStartV13.VisitCoefficientGlobalBochner
import ColdStartV13.VisitRetainedArrayBayes
import ColdStartV13.ExactLMCMixing
/-! The projected Bochner estimate under the actual drawn source array,
not an abstract law with postulated Hessian and partition. -/
namespace ColdStartV13.VisitCoefficientSourceBochner
open MeasureTheory ProbabilityTheory Set Finset Real
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientArrayCurvature ColdStartV13.VisitCoefficientGlobalBochner
open ColdStartV13.VisitCoefficientProjectedBochner ColdStartV13.VisitRankOneGaussian
open ColdStartV13.GaussianGibbsIBP ColdStartV13.ExactLMCMixing
open ColdStartV13.WarmArrayLikelihood ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.RetainedWarmLikelihood
open private map_weighted_pullback from ColdStartV13.WarmArrayLikelihood
open private tilted_const_add from ColdStartV13.GainHeatTiltLaw
open scoped ENNReal
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d
local notation "Y" => ArraySpace m d
local notation "Γ" => stdGaussian Y
local notation "γ" => stdGaussian X

def axis (β : ℝ) (e : Fin m→ℝ) : X→L[ℝ]Y := lift (fun j => e j/β)

theorem axis_unit {β : ℝ} (hβ : 0<β) (e : Fin m→ℝ) (he : (∑ i, e i^2)=β^2) :
    (axis (d:=d) β e).adjoint.comp (axis β e)=ContinuousLinearMap.id ℝ X := by
  apply lift_isometry
  simp only [div_pow,← sum_div,he,div_self (pow_ne_zero 2 hβ.ne')]

theorem axis_read (β : ℝ) (e : Fin m→ℝ) :
    (axis (d:=d) β e).adjoint=normalizedRead β e := by
  ext x i
  simp only [axis,normalizedRead,smul_apply,PiLp.smul_apply,smul_eq_mul,adjoint_apply_coord]
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem law_density (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hb : 0<β) (hβ : β^2<1) (e : Fin m→ℝ) (he : (∑ i, e i^2)=β^2) :
    (sourceRetainedJoint μ (axis β e) β).fst = (Γ).withDensity
      (fun a => ENNReal.ofReal (exp (ell μ β (normalizedRead β e a)))) := by
  let J := axis (d:=d) β e
  let f := fun a : X×Y => replaceProjection J a.1 a.2
  let obs := fun a : X×X => β • a.1+√(1-β^2) • a.2
  let D := fun x : X => ENNReal.ofReal (exp (ell μ β x))
  have hd : Measurable D := (Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).measurable.ennreal_ofReal
  have hJ := axis_unit (d:=d) hb e he
  have hf : Measurable f := by unfold f replaceProjection; fun_prop
  have ho : Measurable obs := by unfold obs; fun_prop
  have hsource : (sourceRetainedJoint μ J β).fst = ((retainedLaw μ β).prod Γ).map f := by
    unfold sourceRetainedJoint Measure.fst retainedLaw
    rw [Measure.map_map measurable_fst (by unfold replaceProjection; fun_prop)]
    have hprod := Measure.map_prod_map (μ.prod γ) Γ ho measurable_id
    rw [Measure.map_id] at hprod
    rw [hprod,Measure.map_map hf (ho.prodMap measurable_id)]
    rfl
  rw [hsource,retainedLaw_eq_tilted_reference_density μ hβ,prod_withDensity_left hd]
  let d' := fun a : Y => D (J.adjoint a)
  have hdim : d' ∘ f = D ∘ Prod.fst := by
    funext a
    exact congrArg D (read_replacement J hJ a.1 a.2)
  change (((γ).prod Γ).withDensity (D ∘ Prod.fst)).map f = _
  have hd' : Measurable d' := hd.comp J.adjoint.continuous.measurable
  rw [← hdim,map_weighted_pullback _ hf hd']
  have hstd : ((γ).prod Γ).map f = Γ := replaceProjection_stdLaw J hJ
  rw [hstd]
  simp only [d',J,axis_read,D]

theorem source_gibbs (μ : Measure X) [IsProbabilityMeasure μ]
    {β : ℝ} (hb : 0<β) (hβ : β^2<1) (e : Fin m→ℝ) (he : (∑ i, e i^2)=β^2) :
    (sourceRetainedJoint μ (axis β e) β).fst = gibbs (arrayV μ β e) ∧
    Integrable (fun a => exp (-(arrayV μ β e a))) (volume : Measure Y) := by
  let law := (sourceRetainedJoint μ (axis β e) β).fst
  let W := arrayV (d:=d) μ β e
  let a := fun y : Y => ell μ β (normalizedRead β e y)
  let q := quadratic (E:=Y) 1
  have hq : Integrable (fun y => exp (-q y)) (volume : Measure Y) := quadratic_integrable one_pos
  have hqm (y : Y) : q y = quad y := by unfold q quadratic quad; ring
  have hE : law = (Γ).withDensity (fun x => ENNReal.ofReal (exp (a x))) := law_density μ hb hβ e he
  have hI : (∫⁻ y, ENNReal.ofReal (exp (a y)) ∂Γ)=1 := by
    have h := congrArg (fun σ : Measure Y => σ univ) hE.symm
    simpa only [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,measure_univ] using h
  have ha : Continuous a := (ell_contDiff μ hβ).continuous.comp (normalizedRead β e).continuous
  have hai : Integrable (fun y => exp (a y)) Γ :=
    ⟨(Real.continuous_exp.comp ha).aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (ae_of_all _ (fun _ => exp_nonneg _))).2 (hI.trans_lt ENNReal.one_lt_top)⟩
  have ham : (∫ y, exp (a y) ∂Γ)=1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hai (ae_of_all _ (fun _ => exp_nonneg _))
    rw [hI] at h
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun _ => exp_nonneg _)),ENNReal.toReal_one]
      using congrArg ENNReal.toReal h
  have ht : law = (Γ).tilted a := by rw [hE,Measure.tilted,ham]; simp only [div_one]
  have hfull : law = gibbs W := by
    rw [ht,gaussian_eq_gibbs_quadratic]
    change ((volume : Measure Y).tilted (fun y => -q y)).tilted a = (volume : Measure Y).tilted (fun y => -W y)
    rw [tilted_tilted hq]
    let c := Real.log (ColdStartV13.HeatEquation.prefactor X 1)
    have hpot : (fun y : Y => -W y) = fun y => c+((fun y => -q y)+a) y := by
      funext y
      dsimp only [W,a,c,Pi.add_apply]
      rw [actual_log_density μ hβ e y,hqm]
      ring
    rw [hpot,tilted_const_add]
  refine ⟨hfull,?_⟩
  by_contra h
  have hz : gibbs W=0 := tilted_of_not_integrable h
  have h0 := congrArg (fun σ : Measure Y => σ univ) (hfull.trans hz)
  simp at h0

theorem source_projected_bochner {J : Type*} [Fintype J]
    (μ : Measure X) [IsProbabilityMeasure μ] {β p : ℝ}
    (hb : 0<β) (hp : 0≤p) (hβ : β^2=p/(1+p)) (e : Fin m→ℝ) (he : (∑ i,e i^2)=β^2)
    (C : Matrix (Fin m×Fin d) J ℝ) (c : ℝ)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a * v a)^2) ≤ c^2 * ∑ a, (v a)^2)
    (f : J→Y→ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (hf2 : ∀ a, Integrable (fun y => (f a y)^2) (sourceRetainedJoint μ (axis β e) β).fst)
    (hdf2 : ∀ a, Integrable (fun y => ‖fderiv ℝ (f a) y‖^2) (sourceRetainedJoint μ (axis β e) β).fst) :
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    let W := arrayV μ β e
    Integrable (fun y => (ColdStartV13.WeightedRowBochner.divergence W (projected C f) y)^2) law ∧
    (∫ y, (ColdStartV13.WeightedRowBochner.divergence W (projected C f) y)^2 ∂law)
       ≤ ∫ y, cost C (1+p) c f y ∂law := by
  intro law W
  have hb' : β^2<1 := by rw [hβ];apply (div_lt_one₀ (by linarith)).mpr; linarith
  obtain ⟨hG,hZ⟩ := source_gibbs μ hb hb' e he
  rw [hG] at hf2 hdf2
  change Integrable _ (sourceRetainedJoint μ (axis β e) β).fst ∧ _ ≤ _
  unfold law
  rw [hG]
  exact global_projected_bochner W (actual_C2 μ hb' e) hZ C f hf hf2 hdf2
    (1+p) c (by linarith) (actual_hessian_coordinates μ hb hp hβ e he) hC
end
end ColdStartV13.VisitCoefficientSourceBochner
#print axioms ColdStartV13.VisitCoefficientSourceBochner.law_density
#print axioms ColdStartV13.VisitCoefficientSourceBochner.source_gibbs
#print axioms ColdStartV13.VisitCoefficientSourceBochner.source_projected_bochner
