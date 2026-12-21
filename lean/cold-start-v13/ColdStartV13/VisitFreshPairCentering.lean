import ColdStartV13.GainFieldLipschitz
import ColdStartV13.ObservationVelocity
import ColdStartV13.VisitFreshPullback
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped NNReal ProbabilityTheory
namespace ColdStartV13.VisitFreshPairCentering
open GaussianObservationTwo GaussianObservation ForceMixing GibbsCurvature GaussianConvolution
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
open private measurable_channelNoise from ColdStartV13.GaussianObservationTwo
open private position_mean_sub from ColdStartV13.ObservationVelocity
open private gradient_lipschitz_memLp from ColdStartV13.ForceMixing
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


abbrev P := E × E
private noncomputable def noiseMap (g₁ g₂ : ℝ) : (E×E) →L[ℝ] (E×E) :=
  let c := rowCos g₁ g₂
  let d := rowSin g₁ g₂
  let S := ((noiseScale g₁ g₂) • ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E)
  ((rotate c d).comp S).comp (rotate c (-d))
private noncomputable def gainMap (k₁ k₂ : ℝ) : E →L[ℝ] P (E:=E) :=
  (k₁ • ContinuousLinearMap.id ℝ E).prod (k₂ • ContinuousLinearMap.id ℝ E)
/-- First moment of the actual two-row observation, directly on its original
Gaussian pair, not by identifying the max norm with a Hilbert norm. -/
theorem pair_observation_mean (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) (g₁ g₂ : ℝ) :
    let ν := (pairObservationJoint μ x r g₁ g₂).fst
    let Q := gradient (smoothedPotential μ r) x
    Integrable (id : (E×E) → (E×E)) ν ∧
      (∫ z, z ∂ν) = (-(r*g₁) • Q,-(r*g₂) • Q) := by
  intro ν Q
  let q := posterior μ r x
  let γ := stdGaussian E
  let η := γ.prod γ
  let M := noiseMap (E:=E) g₁ g₂
  let G := gainMap (E:=E) (g₁/r) (g₂/r)
  let raw := fun z : E×(E×E) => G (z.1-x)+M z.2
  have hrm : Measurable raw := by dsimp [raw]; fun_prop
  have hν : ν = (q.prod η).map raw := by
    unfold ν pairObservationJoint Measure.fst
    rw [Measure.map_map measurable_fst (by have := measurable_channelNoise (E:=E) g₁ g₂; fun_prop)]
    rfl
  have hq := PosteriorMoments.position_memLp μ hr x
  let : IsProbabilityMeasure q := hq.1
  have hpos : Integrable (fun z : E => z-x) q :=
    (hq.2.integrable (by norm_num)).sub (integrable_const x)
  have hγ : Integrable (id : E → E) γ := IsGaussian.integrable_id
  have hη₁ : Integrable (fun z : E×E => z.1) η := hγ.comp_fst γ
  have hη₂ : Integrable (fun z : E×E => z.2) η := hγ.comp_snd γ
  have hη : Integrable (id : E×E → E×E) η := hη₁.prodMk hη₂
  have hη0 : (∫ z, z ∂η) = 0 := by
    change (∫ z : E×E, (z.1,z.2) ∂η) = 0
    rw [integral_pair hη₁ hη₂,integral_fun_fst (fun z : E => z),integral_fun_snd (fun z : E => z)]
    simp only [probReal_univ,one_smul,show (∫ z, z ∂γ) = 0 from integral_id_stdGaussian]
    rfl
  have hleft : Integrable (fun z : E×(E×E) => G (z.1-x)) (q.prod η) :=
    (G.integrable_comp hpos).comp_fst η
  have hright : Integrable (fun z : E×(E×E) => M z.2) (q.prod η) :=
    (M.integrable_comp hη).comp_snd q
  constructor
  · rw [hν]
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hrm.aemeasurable).2 (hleft.add hright)
  · rw [hν, integral_map (f := (fun z : E×E => z)) hrm.aemeasurable (by fun_prop)]
    change (∫ z : E×(E×E), G (z.1-x)+M z.2 ∂q.prod η) = _
    rw [integral_add hleft hright,integral_fun_fst (fun z : E => G (z-x)),integral_fun_snd (fun z : E×E => M z)]
    simp only [probReal_univ,one_smul]
    rw [G.integral_comp_comm hpos,M.integral_comp_comm (φ:=(fun z : E×E => z)) hη]
    change G (∫ z, z-x ∂q)+M (∫ z, z ∂η) = _
    rw [hη0,map_zero,add_zero,integral_sub (show Integrable (fun z : E => z) q from hq.2.integrable (by norm_num)) (integrable_const x),
      integral_const,probReal_univ,one_smul,show (∫ z, z ∂q)-x = _ from position_mean_sub μ hr x]
    change ((g₁/r) • ((-(r^2)) • Q),(g₂/r) • ((-(r^2)) • Q)) = _
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> field_simp


/-- Both conditional-force means needed by the pair score follow at C¹. -/
theorem pair_centered_inputs {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => exp (-F a)) (volume : Measure E))
    (x : E) {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2<1) :
    let μ := gibbs F
    let ν := (pairObservationJoint μ x r g₁ g₂).fst
    let Q := fun z : E×E => meanForce μ F (r*noiseScale g₁ g₂) (x+r • (g₁ • z.1+g₂ • z.2))
    let Q₀ := meanForce μ F r x
    Integrable (id : E×E → E×E) ν ∧ Integrable Q ν ∧
      (∫ z, z ∂ν) = (-(r*g₁) • Q₀,-(r*g₂) • Q₀) ∧ (∫ z, Q z ∂ν) = Q₀ := by
  intro μ ν Q Q₀
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂) := pairObservation_probability μ x hr g₁ g₂
  let κ := pairPosteriorKernel μ x r g₁ g₂
  let : IsMarkovKernel κ := pairPosteriorKernel_markov μ x hr hg
  have hbase : (ν ⊗ₘ κ).snd = posterior μ r x := by
    rw [←pairObservationJoint_disintegrates μ x hr hg]
    exact pairObservation_snd μ x r g₁ g₂
  have hgrad : Integrable (gradient F) (ν ⊗ₘ κ).snd := by
    rw [hbase]
    have := (PosteriorMoments.position_memLp μ hr x).1
    exact (gradient_lipschitz_memLp μ hL hr x).integrable (by norm_num)
  have hQ := kernelMean_integrable ν κ hgrad
  have hm := integral_kernelMean ν κ hgrad
  have he : kernelMean κ (gradient F) = Q := by
    funext z
    change (∫ a, gradient F a ∂pairPosteriorKernel μ x r g₁ g₂ z) = _
    rw [pairPosteriorKernel_apply]
    rfl
  rw [he] at hQ hm
  have h := pair_observation_mean μ x hr g₁ g₂
  refine ⟨h.1,hQ,?_,?_⟩
  · change (∫ z, z ∂ν) = (-(r*g₁) • meanForce (gibbs F) F r x,-(r*g₂) • meanForce (gibbs F) F r x)
    rw [meanForce_eq_gradient_smoothed hF hL hZ hr x]
    exact h.2
  · rw [hbase] at hm
    exact hm


/-- Exact cancellation of the actual paired pre-adjoint vector under the
inverse numerical chart; no bound at the entering center is imposed. -/
theorem pair_preadjoint_mean {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => exp (-F a)) (volume : Measure E))
    (x : E) {r g₁ g₂ : ℝ} (hr : 0 < r) (hg : g₁^2+g₂^2<1)
    (Θ : (E×E) ≃ᵐ (E×E)) {H : ℝ≥0} (hinv : LipschitzWith H Θ.symm) :
    let μ := gibbs F
    let ν := (pairObservationJoint μ x r g₁ g₂).fst
    let σ := ν.map Θ.symm
    let Q := fun z : E×E => meanForce μ F (r*noiseScale g₁ g₂) (x+r • (g₁ • z.1+g₂ • z.2))
    let Q₀ := meanForce μ F r x
    Integrable (id : (E×E) → (E×E)) σ ∧
      (∫ a, Q (Θ a)-Q₀ ∂σ) = 0 ∧
      (∫ a, Θ a-a+((r*g₁) • Q (Θ a),(r*g₂) • Q (Θ a)) ∂σ) = -(∫ a, a ∂σ) := by
  intro μ ν σ Q Q₀
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂) := pairObservation_probability μ x hr g₁ g₂
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂).fst)
  obtain ⟨hi,hq,hmean,ht⟩ := pair_centered_inputs hF hL hZ x hr hg
  have hi' : Integrable (fun z : E×E => Θ.symm z) ν := by
    refine ((integrable_const (‖Θ.symm 0‖:ℝ)).add (hi.norm.const_mul (H:ℝ))).mono' Θ.symm.measurable.aestronglyMeasurable ?_
    filter_upwards with z
    have h := hinv.dist_le_mul z 0
    simp only [dist_eq_norm,sub_zero] at h
    change ‖Θ.symm z‖ ≤ ‖Θ.symm 0‖ + H*‖z‖
    exact (norm_le_norm_add_norm_sub' (Θ.symm z) (Θ.symm 0)).trans (add_le_add le_rfl h)
  refine ⟨(integrable_map_equiv Θ.symm _).2 hi',?_,?_⟩
  · change (∫ a, Q (Θ a)-Q₀ ∂ν.map Θ.symm) = _
    rw [integral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply]
    rw [integral_sub hq (integrable_const _),ht,integral_const,probReal_univ,one_smul,sub_self]
  · let G := gainMap (E:=E) (r*g₁) (r*g₂)
    change (∫ a, Θ a-a+G (Q (Θ a)) ∂ν.map Θ.symm) = -(∫ a, a ∂ν.map Θ.symm)
    rw [integral_map_equiv,integral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply]
    have hsub : Integrable (fun z : E×E => z-Θ.symm z) ν := hi.sub hi'
    have hsm : Integrable (fun z => G (Q z)) ν := G.integrable_comp hq
    have hi0 : Integrable (fun z : E×E => z) ν := hi
    rw [integral_add hsub hsm,integral_sub hi0 hi',G.integral_comp_comm (φ:=Q) hq]
    change (∫ z, z ∂ν)-(∫ z, Θ.symm z ∂ν)+G (∫ z, Q z ∂ν) = _
    rw [show (∫ z, z ∂ν) = _ from hmean,show (∫ z, Q z ∂ν)=Q₀ from ht]
    change (-(r*g₁) • Q₀,-(r*g₂) • Q₀) - (∫ z, Θ.symm z ∂ν) + ((r*g₁) • Q₀,(r*g₂) • Q₀) = _
    simp only [neg_smul,← Prod.neg_mk]
    abel

private theorem deviation {X Y : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (σ : Measure X) [IsProbabilityMeasure σ]
    (hi : Integrable (id : X → X) σ) (T : X → Y) (hT : Integrable T σ)
    {K : ℝ≥0} (hK : LipschitzWith K T) (a : X) :
    ‖T a - ∫ z, T z ∂σ‖ ≤ K*(‖a‖ + ∫ z, ‖z‖ ∂σ) := by
  have hdiff : Integrable (fun z => T a - T z) σ := (integrable_const (T a)).sub hT
  have hmajor : Integrable (fun z : X => (K:ℝ)*(‖a‖+‖z‖)) σ :=
    ((integrable_const ‖a‖).add hi.norm).const_mul _
  calc
    _ = ‖∫ z, T a - T z ∂σ‖ := by rw [integral_sub (integrable_const _) hT,integral_const,probReal_univ,one_smul]
    _ ≤ ∫ z, ‖T a-T z‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : X, (K:ℝ)*(‖a‖+‖z‖) ∂σ := by
      apply integral_mono hdiff.norm hmajor
      intro z
      have h := hK.dist_le_mul a z
      simp only [dist_eq_norm] at h
      exact h.trans (mul_le_mul_of_nonneg_left (norm_sub_le a z) K.coe_nonneg)
    _ = _ := by
      rw [integral_const_mul,integral_add (integrable_const _) (show Integrable (fun z : X => ‖z‖) σ from hi.norm),
         integral_const,probReal_univ,smul_eq_mul,one_mul]


/-- Exact two-row v13 estimate under the original C¹ potential and curvature
hypotheses. Arbitrary entering center; the only intercept is the pulled
tape's first radius, never a norm of the force at that center. -/
theorem v13_pair_preadjoint_growth {U : E → ℝ} {κ b r g₁ g₂ : ℝ}
    (hk : 1 ≤ κ) (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) (hg : g₁^2+g₂^2<1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (x : E)
    (Θ : (E×E) ≃ᵐ (E×E)) {K H : ℝ≥0} (hΘ : LipschitzWith K Θ) (hinv : LipschitzWith H Θ.symm) (a : E×E) :
    let F := scaledPotential U b
    let μ := gibbs F
    let ν := (pairObservationJoint μ x r g₁ g₂).fst
    let σ := ν.map Θ.symm
    let R : (E×E) →L[ℝ] E := r • (g₁ • ContinuousLinearMap.fst ℝ E E+g₂ • ContinuousLinearMap.snd ℝ E E)
    let Q := fun z : E×E => meanForce μ F (r*noiseScale g₁ g₂) (x+r • (g₁ • z.1+g₂ • z.2))
    let m := ‖a‖ + ∫ z, ‖z‖ ∂σ
    let G := b*‖R‖*K
    ‖Q (Θ a)-meanForce μ F r x‖ ≤ G*m ∧
    ‖Θ a-a+((r*g₁) • Q (Θ a),(r*g₂) • Q (Θ a))‖ ≤ ‖a‖+(K+max ‖r*g₁‖ ‖r*g₂‖*G)*m := by
  intro F μ ν σ R Q m G
  let B := gainMap (E:=E) (r*g₁) (r*g₂)
  have hbmap (z : E) : ‖B z‖ ≤ max ‖r*g₁‖ ‖r*g₂‖ * ‖z‖ := by
    change max ‖(r*g₁) • z‖ ‖(r*g₂) • z‖ ≤ _
    simp only [norm_smul]
    exact max_le (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))
  have hk' := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨b,hb.le⟩:ℝ≥0)
  have hZ := scaled_integrable hb (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let : IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂) := pairObservation_probability μ x hr g₁ g₂
  let : IsProbabilityMeasure ν := inferInstanceAs (IsProbabilityMeasure (pairObservationJoint μ x r g₁ g₂).fst)
  let : IsProbabilityMeasure σ := (Measure.isProbabilityMeasure_map_iff Θ.symm.measurable.aemeasurable).2 inferInstance
  have hs : 0 < noiseScale g₁ g₂ := Real.sqrt_pos.mpr (by
    unfold gainNorm; rw [Real.sq_sqrt (by positivity)]; linarith)
  have hs1 : noiseScale g₁ g₂ ≤ 1 := by
    unfold noiseScale
    exact (Real.sqrt_le_one).2 (by nlinarith only [sq_nonneg (gainNorm g₁ g₂)])
  have ht := mul_pos hr hs
  have ht1 : r*noiseScale g₁ g₂ ≤ 1 := (mul_le_mul hr1 hs1 hs.le zero_le_one).trans_eq (by norm_num)
  have hcurv := SmoothGibbsCurvature.v13_normalized_posterior_curvature hk hb ht ht1 hsc
    (hU.differentiable one_ne_zero) hLip x₀ hmode
  have hGF := gradient_lipschitz_of_bounds (smoothedPotential_contDiff μ ht)
    (show 0 ≤ b/(κ+b) by positivity) hb.le hcurv.2.1
  let kQ : ℝ≥0 := ⟨b*‖R‖*(K:ℝ),by positivity⟩
  have hQ : LipschitzWith kQ (fun z => Q (Θ z)) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    have hQG (w : E×E) : Q w = gradient (smoothedPotential μ (r*noiseScale g₁ g₂)) (x+R w) :=
      meanForce_eq_gradient_smoothed hF hFL hZ ht _
    rw [hQG,hQG]
    have h := hGF.dist_le_mul (x+R (Θ y)) (x+R (Θ z))
    change dist _ _ ≤ b*dist (x+R (Θ y)) (x+R (Θ z)) at h
    rw [dist_add_left] at h
    have hR : dist (R (Θ y)) (R (Θ z)) ≤ ‖R‖*dist (Θ y) (Θ z) := by
      simpa only [dist_eq_norm,←map_sub] using R.le_opNorm (Θ y-Θ z)
    change dist _ _ ≤ (b*‖R‖*K)*dist y z
    calc _ ≤ b*dist (R (Θ y)) (R (Θ z)) := h
         _ ≤ b*(‖R‖*(K*dist y z)) := by
           apply mul_le_mul_of_nonneg_left _ hb.le
           exact hR.trans (mul_le_mul_of_nonneg_left (hΘ.dist_le_mul ..) (by positivity))
         _ = _ := by ring
  obtain ⟨hi,hq,hmean,htower⟩ := pair_centered_inputs hF hFL hZ x hr hg
  obtain ⟨hiσ,_,_⟩ := pair_preadjoint_mean hF hFL hZ x hr hg Θ hinv
  change Integrable Q ν at hq
  have hqσ : Integrable (fun z => Q (Θ z)) σ := (integrable_map_equiv Θ.symm _).2 (by simpa only [Function.comp_def,MeasurableEquiv.apply_symm_apply] using hq)
  have hΘσ : Integrable (fun z => Θ z) σ := (integrable_map_equiv Θ.symm _).2 (by simpa [Function.comp_def] using (show Integrable (fun z : E×E => z) ν from hi))
  have hqmean : (∫ z, Q (Θ z) ∂σ) = meanForce μ F r x := by
    change (∫ z, Q (Θ z) ∂ν.map Θ.symm) = _
    rw [integral_map_equiv]; simpa only [MeasurableEquiv.apply_symm_apply] using htower
  have hΘmean : (∫ z, Θ z ∂σ) = - B (meanForce μ F r x) := by
    change (∫ z, Θ z ∂ν.map Θ.symm) = _
    rw [integral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply]
    change (∫ z, z ∂ν) = -((r*g₁) • meanForce μ F r x,(r*g₂) • meanForce μ F r x)
    rw [show (∫ z, z ∂ν) = (-(r*g₁) • meanForce μ F r x,-(r*g₂) • meanForce μ F r x) from hmean]
    simp only [Prod.neg_mk,neg_smul]
  have h1 := deviation σ hiσ _ hqσ hQ a
  have h2 := deviation σ hiσ _ hΘσ hΘ a
  rw [hqmean] at h1
  rw [hΘmean,sub_neg_eq_add] at h2
  refine ⟨h1,?_⟩
  change ‖Θ a-a+B (Q (Θ a))‖ ≤ _
  have he : Θ a-a+B (Q (Θ a)) =
      -a + ((Θ a+B (meanForce μ F r x)) + B (Q (Θ a)-meanForce μ F r x)) := by
    rw [map_sub]; abel
  rw [he]
  calc
    _ ≤ ‖-a‖ + (‖Θ a+B (meanForce μ F r x)‖ + ‖B (Q (Θ a)-meanForce μ F r x)‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ ‖a‖+(K*m+max ‖r*g₁‖ ‖r*g₂‖*(G*m)) := by
      rw [norm_neg]
      exact add_le_add le_rfl (add_le_add h2 ((hbmap _).trans
        (mul_le_mul_of_nonneg_left h1 ((norm_nonneg _).trans (le_max_left ..)))))
    _ = _ := by ring


#print axioms v13_pair_preadjoint_growth


#print axioms pair_preadjoint_mean
#print axioms pair_centered_inputs
#print axioms pair_observation_mean
end
end ColdStartV13.VisitFreshPairCentering