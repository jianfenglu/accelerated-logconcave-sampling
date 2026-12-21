import ColdStartV13.RadialGainVelocity

/-!
# Tangential gain velocity by a compensating Gaussian rotation

A rotation of independent Gaussian drivers preserves their joint law.
Choosing its speed to offset the observation frame's rotation eliminates
the unwanted skew velocity exactly. This avoids differentiating a putative
nonlinear transport flow and gives a genuine weak generator.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.ObservationVelocity
open ColdStartV13.ForceMixing ColdStartV13.RadialGainVelocity
open scoped NNReal ENNReal

namespace ColdStartV13.TangentialGain

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (E×E →L[ℝ] E×E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E×E →L[ℝ] E×E) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (E×(E×E) →L[ℝ] E×E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E×(E×E) →L[ℝ] E×E) := ContinuousLinearMap.toNormedSpace

theorem rotate_point (c d : ℝ) (q : E×E) :
    rotate c d q = (c • q.1 - d • q.2, d • q.1 + c • q.2) := rfl

/-- The quarter-turn in the two-dimensional observation-row space. -/
def quarterTurn : E × E →L[ℝ] E × E := rotate 0 1

theorem rotate_smul_identity (c d : ℝ) :
    rotate (E := E) c d =
      c • ContinuousLinearMap.id ℝ (E × E) + d • quarterTurn := by
  ext p <;> simp [rotate, quarterTurn, sub_eq_add_neg, smul_neg, add_comm]

def spin (θ : ℝ) : E × E →L[ℝ] E × E := rotate (Real.cos θ) (Real.sin θ)

def spinDeriv (θ : ℝ) : E × E →L[ℝ] E × E :=
  (-Real.sin θ) • ContinuousLinearMap.id ℝ (E × E) + Real.cos θ • quarterTurn

private theorem smul_fixed_hasDerivAt {f : ℝ → ℝ} {f' θ : ℝ} (hf : HasDerivAt f f' θ)
    (L : E×E →L[ℝ] E×E) : HasDerivAt (fun t => f t • L) (f' • L) θ := by
  let M : ℝ →L[ℝ] (E×E →L[ℝ] E×E) := (ContinuousLinearMap.id ℝ ℝ).smulRight L
  change HasDerivAt (M ∘ f) (M f') θ
  have hM : HasFDerivAt M M (f θ) := M.hasFDerivAt
  exact hM.comp_hasDerivAt θ hf

theorem spin_hasDerivAt (θ : ℝ) : HasDerivAt (spin (E := E)) (spinDeriv θ) θ := by
  unfold spin spinDeriv
  simp only [rotate_smul_identity]
  change HasDerivAt ((fun t => Real.cos t • ContinuousLinearMap.id ℝ (E×E)) +
    (fun t => Real.sin t • quarterTurn)) _ _
  exact (smul_fixed_hasDerivAt (Real.hasDerivAt_cos θ) (ContinuousLinearMap.id ℝ (E×E))).add
    (smul_fixed_hasDerivAt (Real.hasDerivAt_sin θ) (quarterTurn (E:=E)))

theorem spin_zero : spin (E := E) 0 = ContinuousLinearMap.id ℝ (E×E) := by
  simp [spin, rotate_smul_identity]

theorem spinDeriv_zero : spinDeriv (E := E) 0 = quarterTurn := by simp [spinDeriv]

theorem continuous_spin : Continuous (spin (E := E)) := by
  rw [show spin (E:=E) = fun t => Real.cos t • ContinuousLinearMap.id ℝ (E×E) +
      Real.sin t • quarterTurn from funext fun t => rotate_smul_identity (Real.cos t) (Real.sin t)]
  exact (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

theorem continuous_spinDeriv : Continuous (spinDeriv (E := E)) := by unfold spinDeriv; fun_prop

/-- Keep the latent block, apply a linear transformation to the two
independent Gaussian rows, and add the scalar channel mean in row one. -/
def latentPart (r b : ℝ) : E × (E × E) →L[ℝ] E × E :=
  (b/r) • ((ContinuousLinearMap.inl ℝ E E).comp (ContinuousLinearMap.fst ℝ E (E×E)))

def scaleRows (s : ℝ) : E × E →L[ℝ] E × E :=
  (s • ContinuousLinearMap.fst ℝ E E).prod (ContinuousLinearMap.snd ℝ E E)

def noisePart (s : ℝ) (θ : ℝ) : E × (E × E) →L[ℝ] E × E :=
  (scaleRows s).comp ((spin (-θ/s)).comp (ContinuousLinearMap.snd ℝ E (E×E)))

def noisePartDeriv (s : ℝ) (θ : ℝ) : E × (E × E) →L[ℝ] E × E :=
  (scaleRows s).comp (((-1/s) • spinDeriv (-θ/s)).comp (ContinuousLinearMap.snd ℝ E (E×E)))

theorem noisePart_hasDerivAt (s θ : ℝ) :
    HasDerivAt (noisePart (E := E) s) (noisePartDeriv s θ) θ := by
  have ha : HasDerivAt (fun t : ℝ => -t/s) (-1/s) θ := (hasDerivAt_id θ).neg.div_const _
  have hcos := smul_fixed_hasDerivAt ha.cos (ContinuousLinearMap.id ℝ (E×E))
  have hsin := smul_fixed_hasDerivAt ha.sin (quarterTurn (E:=E))
  have hn : HasDerivAt (fun t => spin (E:=E) (-t/s)) ((-1/s) • spinDeriv (-θ/s)) θ := by
    simp only [spin, rotate_smul_identity, spinDeriv]
    change HasDerivAt ((fun t => Real.cos (-t/s) • ContinuousLinearMap.id ℝ (E×E)) +
      (fun t => Real.sin (-t/s) • quarterTurn)) _ _
    convert hcos.add hsin using 1
    simp [smul_add, smul_smul, mul_comm, mul_neg]
  have hc := (hasDerivAt_const θ (scaleRows (E := E) s)).clm_comp
    (hn.clm_comp (hasDerivAt_const θ (ContinuousLinearMap.snd ℝ E (E×E))))
  change HasDerivAt (fun t => noisePart s t) _ _
  simpa [noisePartDeriv, noisePart] using hc

def movingFrame (c d r b s θ : ℝ) : E × (E × E) →L[ℝ] E × E :=
  (rotate c d).comp ((spin θ).comp (latentPart r b + noisePart s θ))

def movingFrameDeriv (c d r b s θ : ℝ) : E × (E × E) →L[ℝ] E × E :=
  (rotate c d).comp
    ((spinDeriv θ).comp (latentPart r b + noisePart s θ) + (spin θ).comp (noisePartDeriv s θ))

theorem movingFrame_hasDerivAt (c d r b s θ : ℝ) :
    HasDerivAt (movingFrame (E := E) c d r b s) (movingFrameDeriv c d r b s θ) θ := by
  have hm := (spin_hasDerivAt (E := E) θ).clm_comp
    ((hasDerivAt_const θ (latentPart (E := E) r b)).add (noisePart_hasDerivAt s θ))
  change HasDerivAt (fun t => movingFrame c d r b s t) _ _
  simpa [movingFrame, movingFrameDeriv, add_comm] using
    (hasDerivAt_const θ (rotate (E := E) c d)).clm_comp hm

theorem continuous_movingFrameDeriv (c d r b s : ℝ) :
    Continuous (movingFrameDeriv (E := E) c d r b s) := by
  have hn : Continuous (noisePart (E := E) s) :=
    continuous_iff_continuousAt.mpr fun t => (noisePart_hasDerivAt s t).continuousAt
  have hnd : Continuous (noisePartDeriv (E := E) s) := by
    have hn'' : Continuous (fun t : ℝ => (-1/s) • spinDeriv (E:=E) (-t/s)) := by
      simp only [spinDeriv, smul_add, smul_smul]
      fun_prop
    unfold noisePartDeriv
    exact continuous_const.clm_comp (hn''.clm_comp continuous_const)
  unfold movingFrameDeriv
  exact continuous_const.clm_comp
    ((continuous_spinDeriv.clm_comp (continuous_const.add hn)).add (continuous_spin.clm_comp hnd))

theorem movingFrame_zero_eq (c d r b : ℝ) (x : E) (p : E × (E × E)) :
    movingFrame c d r b (gainScale b) 0 (p.1-x,p.2) =
      rotate c d (rawObservation x r b (p.1,p.2.1),p.2.2) := by
  simp [movingFrame, spin_zero, noisePart, latentPart, scaleRows, rawObservation,
    ← map_add, ← map_smul, add_comm]

theorem movingFrameDeriv_zero (c d r b : ℝ) {s : ℝ} (hs : 0 < s)
    (x : E) (p : E × (E × E)) :
    movingFrameDeriv c d r b s 0 (p.1-x,p.2) =
      rotate c d (0,(b/r) • (p.1-x) + (s-1/s) • p.2.1) := by
  rw [movingFrameDeriv, spinDeriv_zero, spin_zero]
  simp only [ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.id_apply, noisePart, noisePartDeriv, neg_zero, zero_div, spin_zero,
    spinDeriv_zero]
  congr 1
  have hsc : s * s⁻¹ = 1 := mul_inv_cancel₀ hs.ne'
  apply Prod.ext
  · simp [quarterTurn, rotate_point, latentPart, scaleRows, smul_smul, neg_div, hsc]
  · simp [quarterTurn, rotate_point, latentPart, scaleRows, add_smul, neg_div, add_assoc, sub_eq_add_neg]

theorem movingFrame_tangent (c d r : ℝ) {b : ℝ} (hb : b^2 < 1)
    (x : E) (p : E × (E × E)) :
    movingFrameDeriv c d r b (gainScale b) 0 (p.1-x,p.2) =
      rotate c d (0,b • rawVelocity x r b (p.1,p.2.1)) := by
  let s := gainScale b
  have hs := gainScale_pos hb
  have hsq : s^2 = 1-b^2 := gainScale_sq hb
  rw [movingFrameDeriv_zero _ _ _ _ hs]
  have hcoeff : s-1/s = -(b*(b/s)) := by
    field_simp [(show s ≠ 0 from hs.ne')]
    nlinarith [hsq]
  unfold rawVelocity
  rw [hcoeff]
  congr 1
  apply Prod.ext
  · rfl
  · change _ = b • ((1/r) • (p.1-x) - (b/s) • p.2.1)
    module


section LinearTestDerivative

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : Type*} [MeasurableSpace A]

/-- Differentiate an integrable-input linear operator path against a bounded
C¹ test. Local continuity of operator derivative provides domination
uniformly in the parameter, controlled by the actual L¹ input norm. -/
private theorem integral_linear_path_hasDerivAt
    (μ : Measure A) [IsProbabilityMeasure μ] (z : A → V) (hz : Integrable z μ)
    (P P' : ℝ → V →L[ℝ] W) (hP : ∀ t, HasDerivAt P (P' t) t)
    (hP' : Continuous P') (φ : W → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ y, ‖φ y‖ ≤ B) (hC : ∀ y, ‖fderiv ℝ φ y‖ ≤ C) (t : ℝ) :
    Integrable (fun a => fderiv ℝ φ (P t (z a)) (P' t (z a))) μ ∧
    HasDerivAt (fun b => ∫ a, φ (P b (z a)) ∂μ)
      (∫ a, fderiv ℝ φ (P t (z a)) (P' t (z a)) ∂μ) t := by
  let K := ‖P' t‖ + 1
  let S := {b | ‖P' b‖ < K}
  have hS : S ∈ nhds t := hP'.continuousAt.norm.eventually_lt continuousAt_const (by dsimp [K]; linarith)
  let f := fun b a => φ (P b (z a))
  let f' := fun b a => fderiv ℝ φ (P b (z a)) (P' b (z a))
  have hDφ := (contDiff_one_iff_fderiv.mp hφ).2
  have hfm (b : ℝ) : AEStronglyMeasurable (f b) μ :=
    hφ.continuous.comp_aestronglyMeasurable ((P b).continuous.comp_aestronglyMeasurable hz.1)
  have hf'm (b : ℝ) : AEStronglyMeasurable (f' b) μ := by
    have hm₁ := hDφ.comp_aestronglyMeasurable ((P b).continuous.comp_aestronglyMeasurable hz.1)
    have hm₂ := (P' b).continuous.comp_aestronglyMeasurable hz.1
    have hEval : Continuous (fun u : (W →L[ℝ] ℝ) × W => u.1 u.2) := continuous_fst.clm_apply continuous_snd
    exact hEval.comp_aestronglyMeasurable (hm₁.prodMk hm₂)
  have hfI : Integrable (f t) μ := Integrable.of_bound (hfm t) B
    (Filter.Eventually.of_forall fun a => hB _)
  have hcb : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hL (a : A) (b : ℝ) (hb : b ∈ S) : ‖f' b a‖ ≤ (C*K) * ‖z a‖ := by
    change ‖fderiv ℝ φ (P b (z a)) (P' b (z a))‖ ≤ _
    calc
      _ ≤ ‖fderiv ℝ φ (P b (z a))‖ * ‖P' b (z a)‖ := (fderiv ℝ φ (P b (z a))).le_opNorm _
      _ ≤ C * (K * ‖z a‖) :=
        mul_le_mul (hC _) (((P' b).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)))
          (norm_nonneg _) hcb
      _ = _ := (mul_assoc _ _ _).symm
  have hd (a : A) (b : ℝ) : HasDerivAt (fun q => f q a) (f' b a) b := by
    exact ((contDiff_one_iff_fderiv.mp hφ).1 (P b (z a))).hasFDerivAt.comp_hasDerivAt b
      (by simpa only [map_zero, add_zero] using (hP b).clm_apply (hasDerivAt_const b (z a)))
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := f) (F' := f') (bound := fun a => (C*K) * ‖z a‖) hS
    (Filter.Eventually.of_forall hfm) hfI (hf'm t)
    (Filter.Eventually.of_forall hL) (hz.norm.const_mul _)
    (Filter.Eventually.of_forall fun a b _ => hd a b)

end LinearTestDerivative

section Laws

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def angularCos (c d θ : ℝ) : ℝ := c * Real.cos θ - d * Real.sin θ
def angularSin (c d θ : ℝ) : ℝ := d * Real.cos θ + c * Real.sin θ

theorem angular_unit (c d : ℝ) (h : c^2+d^2=1) (θ : ℝ) :
    angularCos c d θ ^ 2 + angularSin c d θ ^ 2 = 1 := by
  unfold angularCos angularSin
  calc
    _ = (c^2+d^2)*(Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = 1 := by rw [h, Real.sin_sq_add_cos_sq, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rotate_comp_spin (c d θ : ℝ) :
    (rotate (E := E) c d).comp (spin θ) =
      rotate (angularCos c d θ) (angularSin c d θ) := by
  apply ContinuousLinearMap.ext
  intro p
  rw [ContinuousLinearMap.comp_apply, spin]
  simp only [rotate_point, angularCos, angularSin]
  apply Prod.ext <;> dsimp <;> module

/-- The preliminary scalar channel and the original latent sample,
retaining the unused independent standard Gaussian row. -/
def baseJointWithAncillary (x : E) (r b : ℝ) (q : E × (E × E)) : (E × E) × E :=
  ((rawObservation x r b (q.1,q.2.1),q.1),q.2.2)

private theorem baseJointWithAncillary_measurable (x : E) (r b : ℝ) :
    Measurable (baseJointWithAncillary x r b) := by unfold baseJointWithAncillary rawObservation; fun_prop

theorem baseJointWithAncillary_map (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) (b : ℝ) :
    ((posterior μ r x).prod ((stdGaussian E).prod (stdGaussian E))).map (baseJointWithAncillary x r b) =
      (linearObservationJoint μ x r b (gainScale b)).prod (stdGaussian E) := by
  let p := posterior μ r x
  let γ := stdGaussian E
  have : IsProbabilityMeasure p := (PosteriorMoments.position_memLp μ hr x).1
  have hAssoc : p.prod (γ.prod γ) = ((p.prod γ).prod γ).map MeasurableEquiv.prodAssoc :=
    (Measure.prodAssoc_prod (μ:=p) (ν:=γ) (τ:=γ)).symm
  change (p.prod (γ.prod γ)).map _ = _
  rw [hAssoc, Measure.map_map (baseJointWithAncillary_measurable x r b) MeasurableEquiv.prodAssoc.measurable]
  let f := fun a : E×E => (rawObservation x r b a, a.1)
  have hf : Measurable f := by unfold f rawObservation; fun_prop
  change ((p.prod γ).prod γ).map (Prod.map f id) = (linearObservationJoint μ x r b (gainScale b)).prod γ
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  rfl

theorem angular_observation_eq_map (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1) (c d : ℝ)
    (h : c^2+d^2=1) (θ : ℝ) :
    let s := gainScale b
    ((posterior μ r x).prod ((stdGaussian E).prod (stdGaussian E))).map
      (fun p => movingFrame c d r b s θ (p.1-x,p.2)) =
      (pairObservationJoint μ x r (b*angularCos c d θ) (b*angularSin c d θ)).fst := by
  intro s
  let p := posterior μ r x
  let γ := stdGaussian E
  let source := p.prod (γ.prod γ)
  let α := -θ/s
  let f := Prod.map (id : E → E) (spin (E:=E) α)
  have : IsProbabilityMeasure p := (PosteriorMoments.position_memLp μ hr x).1
  have hf : Measurable f := measurable_id.prodMap (spin α).continuous.measurable
  have hSource : source.map f = source := by
    unfold source f
    rw [← Measure.map_prod_map _ _ measurable_id (spin α).continuous.measurable, Measure.map_id,
      spin, stdGaussian_prod_rotate _ _ (by rw [add_comm, Real.sin_sq_add_cos_sq])]
  let c' := angularCos c d θ
  let d' := angularSin c d θ
  let e := frame (E:=E) c' d' (angular_unit c d h θ)
  let T := fun p : (E×E)×E => (p.1.1,p.2)
  have hT : Measurable T := by unfold T; fun_prop
  have hP : Measurable (fun p => e (T (baseJointWithAncillary x r b p))) :=
    e.measurable.comp (hT.comp (baseJointWithAncillary_measurable x r b))
  have heq : (fun q : E × (E×E) => movingFrame c d r b s θ (q.1-x,q.2)) =
      (fun q => e (T (baseJointWithAncillary x r b q))) ∘ f := by
    funext q
    change (rotate c d).comp (spin θ) ((latentPart (E:=E) r b + noisePart (E:=E) s θ) (q.1-x,q.2)) =
      rotate c' d' (T (baseJointWithAncillary x r b (f q)))
    rw [rotate_comp_spin]
    simp [c', d', T, f, α, s, baseJointWithAncillary, latentPart, noisePart, scaleRows, rawObservation]
  rw [heq, ← Measure.map_map hP hf, hSource, radial_observation_eq_map μ x hr hb _ _ (angular_unit c d h θ)]
  change source.map (e ∘ (T ∘ baseJointWithAncillary x r b)) = _
  rw [← Measure.map_map e.measurable (hT.comp (baseJointWithAncillary_measurable x r b)),
    ← Measure.map_map hT (baseJointWithAncillary_measurable x r b),
    baseJointWithAncillary_map μ x hr b]
  let J := linearObservationJoint μ x r b s
  have : IsProbabilityMeasure J := scalarObservation_probability μ x hr b s
  change ((J.prod γ).map (Prod.map Prod.fst id)).map e = (J.fst.prod γ).map e
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id]
  rfl

/-- The exact tangential generator of the true two-row gain law under a
rotation of the gain direction, at fixed signed amplitude. The drift is
the perpendicular rotated vector generated by `-r*b • Q`; its radial
component is zero. The derivative is obtained by a change of standard
Gaussian driver, not by an unformalized flow. -/
theorem angular_gain_weak_velocity {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1)
    (c d : ℝ) (h : c^2+d^2=1)
    (φ : E × E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    let μ := gibbs F
    let s := gainScale b
    let γ := stdGaussian E
    let J := (linearObservationJoint μ x r b s).fst
    let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r b z)
    HasDerivAt
      (fun θ => ∫ z, φ z ∂(pairObservationJoint μ x r
        (b*angularCos c d θ) (b*angularSin c d θ)).fst)
      (∫ w, ∫ z, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (0,b • (-r • Q z))) ∂J ∂γ) 0 := by
  intro μ s γ J Q
  let p := posterior μ r x
  let source := p.prod (γ.prod γ)
  let Z := fun u : E×(E×E) => (u.1-x,u.2)
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  have hP := PosteriorMoments.position_memLp μ hr x
  have : IsProbabilityMeasure p := hP.1
  have hZi : Integrable Z source := by
    have hA : Integrable (fun a : E => a-x) (source.fst) := by
      change Integrable _ (p.prod (γ.prod γ)).fst
      rw [Measure.fst_prod]
      have hi : Integrable (fun a : E => a) p := hP.2.integrable (by norm_num)
      exact hi.sub (integrable_const x)
    have hG : Integrable (id : E×E → E×E) (source.snd) := by
      change Integrable _ (p.prod (γ.prod γ)).snd
      rw [Measure.snd_prod]
      have hi : Integrable (id : E → E) γ := IsGaussian.integrable_id
      have h₁ : Integrable (id : E → E) ((γ.prod γ).fst) := by rwa [Measure.fst_prod]
      have h₂ : Integrable (id : E → E) ((γ.prod γ).snd) := by rwa [Measure.snd_prod]
      exact (h₁.comp_measurable measurable_fst).prodMk (h₂.comp_measurable measurable_snd)
    exact (hA.comp_measurable measurable_fst).prodMk (hG.comp_measurable measurable_snd)
  have hRaw := integral_linear_path_hasDerivAt source Z hZi
    (movingFrame c d r b s) (movingFrameDeriv c d r b s)
    (movingFrame_hasDerivAt c d r b s) (continuous_movingFrameDeriv c d r b s)
    φ hφ hB hC 0
  have hTest (t : ℝ) : (∫ z, φ z ∂(pairObservationJoint μ x r
      (b*angularCos c d t) (b*angularSin c d t)).fst) =
      ∫ a, φ (movingFrame c d r b s t (Z a)) ∂source := by
    rw [← angular_observation_eq_map μ x hr hb c d h t]
    exact integral_map (by fun_prop) hφ.continuous.stronglyMeasurable.aestronglyMeasurable
  have hOut := hRaw.2.congr_of_eventuallyEq (Filter.Eventually.of_forall hTest)
  let joint := linearObservationJoint μ x r b s
  let κ := shiftedPosteriorKernel μ x r b s
  have hs := gainScale_pos hb
  have hs2 := gainScale_sq hb
  have hvar : s^2+b^2=1 := by dsimp [s]; linarith
  have : IsProbabilityMeasure joint := scalarObservation_probability μ x hr b s
  have : IsMarkovKernel κ := shiftedPosteriorKernel_markov μ x b hr hs
  have hJ : joint = J ⊗ₘ κ := by
    change _ = (linearObservationJoint μ x r b s).fst ⊗ₘ _
    rw [linearObservation_marginal μ x b hr hs hvar]
    exact linearObservationJoint_factorizes μ x b hr hs hvar
  let P := baseJointWithAncillary x r b
  have hP' : Measurable P := baseJointWithAncillary_measurable x r b
  let T := fun u : (E×E)×E => fderiv ℝ φ (rotate c d (u.1.1,u.2))
    (rotate c d (0,b • conditionalVelocityIntegrand x r b u.1.1 u.1.2))
  have hTm : Continuous T :=
    ((contDiff_one_iff_fderiv.mp hφ).2.comp (by fun_prop)).clm_apply (by
      unfold conditionalVelocityIntegrand
      fun_prop)
  have hEq : (fun a => fderiv ℝ φ (movingFrame c d r b s 0 (Z a))
      (movingFrameDeriv c d r b s 0 (Z a))) = T ∘ P := by
    funext a
    unfold Z s
    rw [movingFrame_zero_eq, movingFrame_tangent c d r hb,
      rawVelocity_eq_conditionalIntegrand x hr hb]
    rfl
  have hMap : source.map P = joint.prod γ := baseJointWithAncillary_map μ x hr b
  have hTi : Integrable T (joint.prod γ) := by
    rw [← hMap]
    exact (integrable_map_measure hTm.stronglyMeasurable.aestronglyMeasurable hP'.aemeasurable).mpr
      (hEq ▸ hRaw.1)
  have hRewrite : (∫ a, fderiv ℝ φ (movingFrame c d r b s 0 (Z a))
      (movingFrameDeriv c d r b s 0 (Z a)) ∂source) =
      ∫ w, ∫ z, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (0,b • (-r • Q z))) ∂J ∂γ := by
    rw [hEq]
    change (∫ a, T (P a) ∂source) = _
    rw [← integral_map hP'.aemeasurable hTm.stronglyMeasurable.aestronglyMeasurable, hMap,
      integral_prod_symm _ hTi]
    apply integral_congr_ae
    filter_upwards [hTi.prod_left_ae] with w hw
    rw [hJ, Measure.integral_compProd (hJ ▸ hw)]
    apply integral_congr_ae
    filter_upwards with z
    let M := (fderiv ℝ φ (rotate c d (z,w))).comp
      ((rotate c d).comp (b • ContinuousLinearMap.inr ℝ E E))
    have hi : Integrable (fun a => conditionalVelocityIntegrand x r b z a) (κ z) := by
      have hp := PosteriorMoments.position_memLp μ (mul_pos hr hs) (shiftedCenter x r b z)
      have hpos : Integrable (fun a : E => a) (κ z) := by
        unfold κ
        rw [shiftedPosteriorKernel_apply]
        have := hp.1
        exact hp.2.integrable (by norm_num)
      unfold conditionalVelocityIntegrand
      exact ((hpos.sub (integrable_const x)).smul _).sub (integrable_const _)
    have hM (u : E) : M u = fderiv ℝ φ (rotate c d (z,w)) (rotate c d (0,b • u)) := by
      have hp : (0,b • u) = b • ((0,u) : E×E) := by simp
      rw [hp, map_smul, map_smul]
      simp [M, ContinuousLinearMap.inr_apply]
    simp only [T, ← hM]
    rw [M.integral_comp_comm hi, scalar_gain_velocity_posterior hF hL hZ x hr hb z]
  rwa [hRewrite] at hOut


end Laws
end
end ColdStartV13.TangentialGain
