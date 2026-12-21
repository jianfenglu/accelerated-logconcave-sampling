import ColdStartV13.GaussianObservation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianPosterior
open scoped ENNReal ProbabilityTheory

namespace ColdStartV13.GaussianObservationTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def rotate (c d : ℝ) : E × E →L[ℝ] E × E :=
  (c • ContinuousLinearMap.fst ℝ E E - d • ContinuousLinearMap.snd ℝ E E).prod
    (d • ContinuousLinearMap.fst ℝ E E + c • ContinuousLinearMap.snd ℝ E E)

private theorem rotate_apply (c d : ℝ) (p : E × E) :
    rotate c d p = (c • p.1 - d • p.2, d • p.1 + c • p.2) := by
  rfl

theorem rotate_inverse (c d : ℝ) (h : c^2+d^2 = 1) (p : E × E) :
    rotate c (-d) (rotate c d p) = p := by
  rw [rotate_apply, rotate_apply]
  ext
  · simp only [smul_sub, smul_add, smul_smul, neg_mul, neg_smul]
    calc
      _ = (c*c + d*d) • p.1 := by rw [add_smul, mul_comm d c]; abel
      _ = _ := by rw [← pow_two, ← pow_two, h, one_smul]
  · simp only [smul_sub, smul_add, smul_smul, neg_mul, neg_smul]
    calc
      _ = (c*c + d*d) • p.2 := by rw [add_smul, mul_comm d c]; abel
      _ = _ := by rw [← pow_two, ← pow_two, h, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Invariance of an actual pair of independent standard Gaussians under
a rotation of the two row coordinates. This is not an assumption of
independence of the rotated coordinates. -/
theorem stdGaussian_prod_rotate (c d : ℝ) (h : c^2+d^2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (rotate c d) =
      (stdGaussian E).prod (stdGaussian E) := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsFiniteMeasure (((stdGaussian E).prod (stdGaussian E)).map (rotate c d)) :=
    Measure.isFiniteMeasure_map _ _
  apply Measure.ext_of_charFunDual
  funext L
  let L₁ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inl ℝ E E)
  let L₂ : StrongDual ℝ E := L.comp (ContinuousLinearMap.inr ℝ E E)
  let u := (toDual ℝ E).symm L₁
  let v := (toDual ℝ E).symm L₂
  have hu : toDual ℝ E u = L₁ := (toDual ℝ E).apply_symm_apply L₁
  have hv : toDual ℝ E v = L₂ := (toDual ℝ E).apply_symm_apply L₂
  have h₁ : (L.comp (rotate c d)).comp (ContinuousLinearMap.inl ℝ E E) =
      c • L₁ + d • L₂ := by
    ext z
    change L (rotate c d (z,0)) = c * L (z,0) + d * L (0,z)
    rw [rotate_apply]
    simp only [smul_zero, sub_zero, add_zero]
    have hp : (c • z, d • z) = c • (z,0) + d • (0,z) := by simp
    rw [hp, map_add, map_smul, map_smul]
    rfl
  have h₂ : (L.comp (rotate c d)).comp (ContinuousLinearMap.inr ℝ E E) =
      -d • L₁ + c • L₂ := by
    ext z
    change L (rotate c d (0,z)) = -d * L (z,0) + c * L (0,z)
    rw [rotate_apply]
    simp only [smul_zero, zero_sub, zero_add]
    have hp : (-(d • z), c • z) = -d • (z,0) + c • (0,z) := by simp
    rw [hp, map_add, map_smul, map_smul]
    rfl
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, h₁, h₂]
  rw [show L.comp (ContinuousLinearMap.inl ℝ E E) = L₁ from rfl,
    show L.comp (ContinuousLinearMap.inr ℝ E E) = L₂ from rfl]
  simp only [charFunDual_stdGaussian, ← hu, ← hv, ← map_smul, ← map_add, LinearIsometryEquiv.norm_map]
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hn : ‖c • u + d • v‖^2 + ‖-d • u + c • v‖^2 = ‖u‖^2+‖v‖^2 := by
    rw [norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, real_inner_smul_right]
    linear_combination (‖u‖^2+‖v‖^2)*h
  have hn' := congrArg (fun z : ℝ => (z : ℂ)) hn
  push_cast at hn'
  linear_combination -(1/2 : ℂ)*hn'

section MeasureTransport
variable {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

private def moveAncillary (p : (A × B) × C) : (A × C) × B :=
  ((p.1.1, p.2), p.1.2)

private theorem compProd_add_ancillary (μ : Measure A) [SFinite μ]
    (κ : Kernel A B) [IsMarkovKernel κ] (ν : Measure C) [SFinite ν] :
    ((μ ⊗ₘ κ).prod ν).map moveAncillary =
      (μ.prod ν) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  refine Measure.ext_of_lintegral _ (fun H hH => ?_)
  have hF : Measurable (fun p : (A × B) × C => H (moveAncillary p)) := by
    unfold moveAncillary
    fun_prop
  have hL : Measurable (fun p : A × B => ∫⁻ c, H (moveAncillary (p,c)) ∂ν) := by
    exact hF.lintegral_prod_right' (ν := ν)
  have hR : Measurable (fun p : A × C => ∫⁻ b, H (p,b) ∂κ p.1) := by
    have he := hH.lintegral_kernel_prod_right' (κ := κ.comap Prod.fst measurable_fst)
    exact he
  rw [lintegral_map hH (by unfold moveAncillary; fun_prop), lintegral_prod _ hF.aemeasurable,
    Measure.lintegral_compProd hL, Measure.lintegral_compProd hH]
  change (∫⁻ a, ∫⁻ b, ∫⁻ c, H ((a,c),b) ∂ν ∂κ a ∂μ) =
    ∫⁻ p, (∫⁻ b, H (p,b) ∂κ p.1) ∂(μ.prod ν)
  rw [lintegral_prod _ hR.aemeasurable]
  refine lintegral_congr fun a => ?_
  have ha : Measurable (Function.uncurry (fun b c => H ((a,c),b))) := by fun_prop
  exact lintegral_lintegral_swap ha.aemeasurable

private theorem map_compProd_observation (μ : Measure A) [SFinite μ]
    (κ : Kernel A C) [IsMarkovKernel κ] (e : A ≃ᵐ B) :
    (μ ⊗ₘ κ).map (fun p => (e p.1, p.2)) =
      (μ.map e) ⊗ₘ κ.comap e.symm e.symm.measurable := by
  have : SFinite (μ.map e) := inferInstance
  refine Measure.ext_of_lintegral _ (fun H hH => ?_)
  have he : Measurable (fun p : A × C => (e p.1, p.2)) := by fun_prop
  have hk := hH.lintegral_kernel_prod_right' (κ := κ.comap e.symm e.symm.measurable)
  have hHe : Measurable (fun p : A × C => H (e p.1, p.2)) := hH.comp he
  rw [lintegral_map hH he, Measure.lintegral_compProd hHe,
    Measure.lintegral_compProd hH, lintegral_map hk e.measurable]
  simp only [Kernel.comap_apply, MeasurableEquiv.symm_apply_apply]

end MeasureTransport

noncomputable def gainNorm (g₁ g₂ : ℝ) : ℝ := Real.sqrt (g₁^2+g₂^2)
noncomputable def rowCos (g₁ g₂ : ℝ) : ℝ :=
  if gainNorm g₁ g₂ = 0 then 1 else g₁ / gainNorm g₁ g₂
noncomputable def rowSin (g₁ g₂ : ℝ) : ℝ :=
  if gainNorm g₁ g₂ = 0 then 0 else g₂ / gainNorm g₁ g₂

private theorem radius_sq (g₁ g₂ : ℝ) : gainNorm g₁ g₂ ^ 2 = g₁^2 + g₂^2 :=
  Real.sq_sqrt (by positivity)

private theorem zero_gain_components {g₁ g₂ : ℝ} (h : gainNorm g₁ g₂ = 0) :
    g₁ = 0 ∧ g₂ = 0 := by
  have ht := radius_sq g₁ g₂
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
  constructor <;> nlinarith [sq_nonneg g₁, sq_nonneg g₂]

theorem row_unit (g₁ g₂ : ℝ) : rowCos g₁ g₂ ^ 2 + rowSin g₁ g₂ ^ 2 = 1 := by
  by_cases h : gainNorm g₁ g₂ = 0
  · simp [rowCos, rowSin, h]
  · simp only [rowCos, rowSin, h, ite_false, div_pow]
    rw [← add_div, ← radius_sq]
    exact div_self (pow_ne_zero 2 h)

theorem gain_components (g₁ g₂ : ℝ) :
    rowCos g₁ g₂ * gainNorm g₁ g₂ = g₁ ∧ rowSin g₁ g₂ * gainNorm g₁ g₂ = g₂ := by
  by_cases h : gainNorm g₁ g₂ = 0
  · obtain ⟨h₁, h₂⟩ := zero_gain_components h
    simp [rowCos, rowSin, h₁, h₂]
  · simp [rowCos, rowSin, h]

theorem zero_gain_frame : rowCos 0 0 = 1 ∧ rowSin 0 0 = 0 := by
  simp [rowCos, rowSin, gainNorm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem rotate_axis (r g₁ g₂ : ℝ) (t : E) :
    rotate (rowCos g₁ g₂) (rowSin g₁ g₂) (((gainNorm g₁ g₂)/r) • t, 0) =
      ((g₁/r) • t, (g₂/r) • t) := by
  obtain ⟨h₁, h₂⟩ := gain_components g₁ g₂
  rw [rotate_apply]
  simp only [smul_zero, sub_zero, add_zero, smul_smul, ← mul_div_assoc, h₁, h₂]

noncomputable def noiseScale (g₁ g₂ : ℝ) : ℝ := Real.sqrt (1 - gainNorm g₁ g₂ ^ 2)

noncomputable def channelNoise (g₁ g₂ : ℝ) (p : E × E) : E × E :=
  let c := rowCos g₁ g₂
  let d := rowSin g₁ g₂
  let y := rotate c (-d) p
  rotate c d (noiseScale g₁ g₂ • y.1, y.2)

/-- The actual two-row observation uses a pair of independent standard
Gaussian noises and the noise operator `R diag(s,1) Rᵀ`, where the first
column of `R` is parallel to the gain. The output is paired with the latent. -/
noncomputable def pairObservationJoint (μ : Measure E) (x : E) (r g₁ g₂ : ℝ) :
    Measure ((E × E) × E) :=
  ((GaussianConvolution.posterior μ r x).prod ((stdGaussian E).prod (stdGaussian E))).map
    (fun p => ((((g₁/r) • (p.1-x), (g₂/r) • (p.1-x)) + channelNoise g₁ g₂ p.2), p.1))

private theorem measurable_channelNoise (g₁ g₂ : ℝ) :
    Measurable (channelNoise (E := E) g₁ g₂) := by
  unfold channelNoise
  fun_prop

theorem pairObservationJoint_eq_rotate_scalar (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (g₁ g₂ : ℝ) (hr : 0 < r) :
    pairObservationJoint μ x r g₁ g₂ =
      (((GaussianObservation.linearObservationJoint μ x r (gainNorm g₁ g₂)
        (noiseScale g₁ g₂)).prod (stdGaussian E)).map moveAncillary).map
      (fun p => (rotate (rowCos g₁ g₂) (rowSin g₁ g₂) p.1, p.2)) := by
  let P := (GaussianConvolution.posterior μ r x)
  let γ := stdGaussian E
  let c := rowCos g₁ g₂
  let d := rowSin g₁ g₂
  let R := rotate (E := E) c d
  let s := noiseScale g₁ g₂
  let b := gainNorm g₁ g₂
  let F : E × E → E × E := fun p => (GaussianObservation.channelMean x r b p.1+s • p.2,p.1)
  let J : (E × E) × E → (E × E) × E := fun p => (R p.1,p.2)
  let H : E × (E × E) → (E × E) × E := fun p =>
    ((((g₁/r) • (p.1-x), (g₂/r) • (p.1-x)) + channelNoise g₁ g₂ p.2), p.1)
  let Q : E × (E × E) → (E × E) × E := fun p =>
    (R (GaussianObservation.channelMean x r b p.1+s • p.2.1,p.2.2),p.1)
  have : IsProbabilityMeasure P := by
    change IsProbabilityMeasure (GaussianConvolution.posterior μ r x)
    rw [← GaussianPosterior.posteriorKernel_apply μ r x]
    have : IsMarkovKernel (GaussianPosterior.posteriorKernel μ r) :=
      GaussianPosterior.posteriorKernel_markov μ hr
    infer_instance
  have hR : Measurable R := R.continuous.measurable
  have hH : Measurable H := by
    have hh := measurable_channelNoise (E := E) g₁ g₂
    unfold H
    fun_prop
  have hJ : Measurable J := by unfold J; fun_prop
  have hF : Measurable F := by unfold F GaussianObservation.channelMean; fun_prop
  have hQ : Measurable Q := by unfold Q GaussianObservation.channelMean; fun_prop
  have hM : Measurable (moveAncillary (A := E) (B := E) (C := E)) := by unfold moveAncillary; fun_prop
  have hprod : (P.prod (γ.prod γ)).map (Prod.map id R) = P.prod (γ.prod γ) := by
    rw [← Measure.map_prod_map P (γ.prod γ) measurable_id hR, Measure.map_id,
      stdGaussian_prod_rotate c d (row_unit g₁ g₂)]
  have hpull : H ∘ Prod.map id R = Q := by
    funext p
    have hinv : rotate c (-d) (R p.2) = p.2 := rotate_inverse c d (row_unit g₁ g₂) p.2
    change ((((g₁/r) • (p.1-x), (g₂/r) • (p.1-x)) +
      R (s • (rotate c (-d) (R p.2)).1, (rotate c (-d) (R p.2)).2)),p.1) = Q p
    rw [hinv, ← rotate_axis r g₁ g₂ (p.1-x), ← map_add]
    simp only [Prod.mk_add_mk, zero_add, Q, R, c, d, b, GaussianObservation.channelMean]
  change (P.prod (γ.prod γ)).map H = ((((P.prod γ).map F).prod γ).map moveAncillary).map J
  conv_lhs => rw [← hprod, Measure.map_map hH (by fun_prop), hpull]
  have hprodF := Measure.map_prod_map (P.prod γ) γ hF measurable_id
  rw [Measure.map_id] at hprodF
  rw [hprodF, Measure.map_map hM (by fun_prop), Measure.map_map hJ (by fun_prop)]
  have hassoc := (measurePreserving_prodAssoc P γ γ).map_eq
  rw [← hassoc, Measure.map_map (by fun_prop) MeasurableEquiv.prodAssoc.measurable]
  rfl

private noncomputable def rotationEquiv (c d : ℝ) (h : c^2+d^2 = 1) : E × E ≃ᵐ E × E where
  toFun := rotate c d
  invFun := rotate c (-d)
  left_inv := rotate_inverse c d h
  right_inv p := by
    have hh : c^2+(-d)^2 = 1 := by simpa only [neg_sq] using h
    simpa only [neg_neg] using rotate_inverse c (-d) hh p
  measurable_toFun := (rotate c d).continuous.measurable
  measurable_invFun := (rotate c (-d)).continuous.measurable

noncomputable def backProjection (g₁ g₂ : ℝ) (z : E × E) : E :=
  (rotate (rowCos g₁ g₂) (-rowSin g₁ g₂) z).1

private theorem measurable_backProjection (g₁ g₂ : ℝ) :
    Measurable (backProjection (E := E) g₁ g₂) := by
  unfold backProjection
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem backProjection_center (x : E) (r g₁ g₂ : ℝ) (z : E × E) :
    GaussianObservation.shiftedCenter x r (gainNorm g₁ g₂) (backProjection g₁ g₂ z) =
      x + r • (g₁ • z.1 + g₂ • z.2) := by
  obtain ⟨h₁,h₂⟩ := gain_components g₁ g₂
  unfold GaussianObservation.shiftedCenter backProjection
  rw [rotate_apply]
  simp only [neg_smul, sub_neg_eq_add, smul_add, smul_smul]
  rw [mul_assoc, mul_comm (gainNorm g₁ g₂) (rowCos g₁ g₂), h₁,
    mul_assoc, mul_comm (gainNorm g₁ g₂) (rowSin g₁ g₂), h₂]

noncomputable def pairLikelihoodRatio (μ : Measure E) (x : E) (r g₁ g₂ : ℝ) (z : E × E) : ℝ≥0∞ :=
  GaussianObservation.likelihoodRatio μ x r (gainNorm g₁ g₂) (noiseScale g₁ g₂)
    (backProjection g₁ g₂ z)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pairLikelihoodRatio_formula (μ : Measure E) (x : E) (r g₁ g₂ : ℝ) (z : E × E) :
    pairLikelihoodRatio μ x r g₁ g₂ z =
      ENNReal.ofReal
        ((prefactor E (r*noiseScale g₁ g₂) *
            normalizer μ (r*noiseScale g₁ g₂) (x + r • (g₁ • z.1 + g₂ • z.2))) /
          (prefactor E r * normalizer μ r x)) := by
  unfold pairLikelihoodRatio GaussianObservation.likelihoodRatio
  rw [backProjection_center]

noncomputable def pairPosteriorKernel (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g₁ g₂ : ℝ) : Kernel (E × E) E :=
  (GaussianObservation.shiftedPosteriorKernel μ x r (gainNorm g₁ g₂) (noiseScale g₁ g₂)).comap
    (backProjection g₁ g₂) (measurable_backProjection g₁ g₂)

theorem pairPosteriorKernel_apply (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r g₁ g₂ : ℝ) (z : E × E) :
    pairPosteriorKernel μ x r g₁ g₂ z =
      GaussianConvolution.posterior μ (r*noiseScale g₁ g₂) (x+r • (g₁ • z.1 + g₂ • z.2)) := by
  rw [pairPosteriorKernel, Kernel.comap_apply, GaussianObservation.shiftedPosteriorKernel_apply,
    backProjection_center]

private theorem measurable_scalarRatio (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) (r b s : ℝ) : Measurable (GaussianObservation.likelihoodRatio μ x r b s) := by
  have hW : Measurable (fun p : E × E => weight (r*s) p.1 p.2) := by unfold weight; fun_prop
  have h' : Measurable (normalizer μ (r*s)) :=
    hW.stronglyMeasurable.integral_prod_right'.measurable
  unfold GaussianObservation.likelihoodRatio GaussianObservation.shiftedCenter
  fun_prop

/-- Actual two-row posterior observation law, including the case of zero gain.
Its observation marginal is the standard Gaussian pair weighted by the ratio
of the new and old Gaussian-smoothed prior densities. -/
theorem pairObservationJoint_factorizes (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} {g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) :
    pairObservationJoint μ x r g₁ g₂ =
      (((stdGaussian E).prod (stdGaussian E)).withDensity (pairLikelihoodRatio μ x r g₁ g₂)) ⊗ₘ
        pairPosteriorKernel μ x r g₁ g₂ := by
  let c := rowCos g₁ g₂
  let d := rowSin g₁ g₂
  let e := rotationEquiv (E := E) c d (row_unit g₁ g₂)
  let γ := stdGaussian E
  let s := noiseScale g₁ g₂
  let b := gainNorm g₁ g₂
  let f := GaussianObservation.likelihoodRatio μ x r b s
  let ν := γ.withDensity f
  let κ := GaussianObservation.shiftedPosteriorKernel μ x r b s
  have hσ : 0 < 1-b^2 := by unfold b; rw [radius_sq]; linarith
  have hs : 0 < s := Real.sqrt_pos.mpr hσ
  have hvar : s^2 + b^2 = 1 := by
    change (Real.sqrt (1-b^2))^2 + b^2 = 1
    rw [Real.sq_sqrt hσ.le]
    ring
  have : IsMarkovKernel κ := GaussianObservation.shiftedPosteriorKernel_markov μ x b hr hs
  have : SFinite ν := inferInstance
  have hf : Measurable f := measurable_scalarRatio μ x r b s
  rw [pairObservationJoint_eq_rotate_scalar μ x g₁ g₂ hr,
    GaussianObservation.linearObservationJoint_factorizes μ x b hr hs hvar]
  change (((ν ⊗ₘ κ).prod γ).map moveAncillary).map (fun p => (e p.1,p.2)) = _
  rw [compProd_add_ancillary, map_compProd_observation]
  have hν : (ν.prod γ).map e = (γ.prod γ).withDensity (pairLikelihoodRatio μ x r g₁ g₂) := by
    unfold ν
    rw [prod_withDensity_left hf,
      ColdStartV13.Reuse.Samplinglib.RadonNikodym.measurableEquiv_map_withDensity e _
        (by fun_prop)]
    change ((γ.prod γ).map (rotate c d)).withDensity _ = _
    rw [stdGaussian_prod_rotate c d (row_unit g₁ g₂)]
    rfl
  rw [hν]
  rfl

theorem pairPosteriorKernel_markov (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) :
    IsMarkovKernel (pairPosteriorKernel μ x r g₁ g₂) := by
  have hs : 0 < noiseScale g₁ g₂ := by
    unfold noiseScale
    exact Real.sqrt_pos.mpr (by rw [radius_sq]; linarith)
  have : IsMarkovKernel (GaussianObservation.shiftedPosteriorKernel μ x r
      (gainNorm g₁ g₂) (noiseScale g₁ g₂)) :=
    GaussianObservation.shiftedPosteriorKernel_markov μ x (gainNorm g₁ g₂) hr hs
  unfold pairPosteriorKernel
  infer_instance

theorem pairObservation_marginal (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) :
    (pairObservationJoint μ x r g₁ g₂).fst =
      ((stdGaussian E).prod (stdGaussian E)).withDensity (pairLikelihoodRatio μ x r g₁ g₂) := by
  have : IsMarkovKernel (pairPosteriorKernel μ x r g₁ g₂) :=
    pairPosteriorKernel_markov μ x hr hg
  rw [pairObservationJoint_factorizes μ x hr hg, Measure.fst_compProd]

theorem pairObservationJoint_disintegrates (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2 < 1) :
    pairObservationJoint μ x r g₁ g₂ =
      (pairObservationJoint μ x r g₁ g₂).fst ⊗ₘ pairPosteriorKernel μ x r g₁ g₂ := by
  rw [pairObservation_marginal μ x hr hg]
  exact pairObservationJoint_factorizes μ x hr hg

/-- At zero gain the raw generator is exactly the independent product of
the standard Gaussian pair and the unmodified posterior. -/
theorem pairObservationJoint_zero_gain (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) :
    pairObservationJoint μ x r 0 0 =
      ((stdGaussian E).prod (stdGaussian E)).prod (GaussianConvolution.posterior μ r x) := by
  have : IsMarkovKernel (posteriorKernel μ r) := posteriorKernel_markov μ hr
  have : IsProbabilityMeasure (GaussianConvolution.posterior μ r x) := by
    rw [← posteriorKernel_apply]
    infer_instance
  have hZ (p : E × E) : channelNoise 0 0 p = p := by
    obtain ⟨hc,hd⟩ := zero_gain_frame
    simp [channelNoise, hc, hd, rotate_apply, noiseScale, gainNorm]
  unfold pairObservationJoint
  have hfun : (fun p : E × (E × E) =>
      (((0/r) • (p.1-x), (0/r) • (p.1-x)) + channelNoise 0 0 p.2, p.1)) = Prod.swap := by
    funext p
    simp only [zero_div, zero_smul, hZ]
    change ((0 : E × E) + p.2, p.1) = p.swap
    rw [zero_add]
    rfl
  rw [hfun, Measure.prod_swap]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Coefficients of the actual linear noise generator in the original frame. -/
theorem channelNoise_apply_coeffs (g₁ g₂ : ℝ) (p : E × E) :
    let c := rowCos g₁ g₂
    let d := rowSin g₁ g₂
    let s := noiseScale g₁ g₂
    let B₁₁ := c^2*s+d^2
    let B₁₂ := c*d*(s-1)
    let B₂₂ := d^2*s+c^2
    channelNoise g₁ g₂ p =
      (B₁₁ • p.1 + B₁₂ • p.2, B₁₂ • p.1 + B₂₂ • p.2) := by
  dsimp only [channelNoise]
  rw [rotate_apply, rotate_apply]
  ext <;> simp only [smul_sub, smul_add, smul_smul, neg_smul] <;> module

/-- The two-by-two noise coefficient matrix above squares to `I-ggᵀ`.
The covariance of each original driving Gaussian is the identity, and
the drivers are independent. -/
theorem noise_row_matrix_square {g₁ g₂ : ℝ} (hg : g₁^2+g₂^2 < 1) :
    let c := rowCos g₁ g₂
    let d := rowSin g₁ g₂
    let s := noiseScale g₁ g₂
    let B₁₁ := c^2*s+d^2
    let B₁₂ := c*d*(s-1)
    let B₂₂ := d^2*s+c^2
    B₁₁^2+B₁₂^2 = 1-g₁^2 ∧ B₁₁*B₁₂+B₁₂*B₂₂ = -g₁*g₂ ∧ B₁₂^2+B₂₂^2 = 1-g₂^2 := by
  intro c d s B₁₁ B₁₂ B₂₂
  let b := gainNorm g₁ g₂
  have hs : s^2 = 1-b^2 := Real.sq_sqrt (by
    rw [radius_sq]
    linarith)
  have hu : c^2+d^2 = 1 := row_unit g₁ g₂
  have hc : c*b = g₁ := (gain_components g₁ g₂).1
  have hd : d*b = g₂ := (gain_components g₁ g₂).2
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = (c^2+d^2)*(c^2*s^2+d^2) := by dsimp [B₁₁, B₁₂]; ring
      _ = _ := by rw [hu, one_mul, hs, ← hc]; linear_combination hu
  · calc
      _ = (s^2-1)*c*d*(c^2+d^2) := by dsimp [B₁₁, B₁₂, B₂₂]; ring
      _ = _ := by rw [hu, mul_one, hs, ← hc, ← hd]; ring
  · calc
      _ = (c^2+d^2)*(d^2*s^2+c^2) := by dsimp [B₁₂, B₂₂]; ring
      _ = _ := by rw [hu, one_mul, hs, ← hd]; linear_combination hu

end ColdStartV13.GaussianObservationTwo
