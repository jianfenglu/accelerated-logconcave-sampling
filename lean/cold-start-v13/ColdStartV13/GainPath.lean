import ColdStartV13.TangentialGain

/-!
# Smooth square root and joint differentiability of the true two-row gain law

A nonpolar representation of the square root is smooth throughout the
open gain disk, including zero. We identify it with the checked raw
generator before differentiating bounded C¹ tests with bounded derivative.
-/
open MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.GaussianConvolution ColdStartV13.GibbsCurvature
open ColdStartV13.GaussianPosterior ColdStartV13.GaussianObservation
open ColdStartV13.GaussianObservationTwo ColdStartV13.ObservationVelocity
open ColdStartV13.ForceMixing ColdStartV13.RadialGainVelocity ColdStartV13.TangentialGain
open scoped NNReal ENNReal

namespace ColdStartV13.GainPath

noncomputable section

abbrev Gain := ℝ × ℝ

def disk : Set Gain := {g | g.1^2 + g.2^2 < 1}

theorem disk_open : IsOpen disk :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

def radius (g : Gain) : ℝ := Real.sqrt (1 - (g.1^2 + g.2^2))
def denom (g : Gain) : ℝ := 1 + radius g
def coeff11 (g : Gain) : ℝ := 1 - g.1^2 / denom g
def coeff12 (g : Gain) : ℝ := -(g.1*g.2) / denom g
def coeff22 (g : Gain) : ℝ := 1 - g.2^2 / denom g

theorem radius_eq_scale (g : Gain) : radius g = noiseScale g.1 g.2 := by
  unfold radius noiseScale gainNorm
  rw [Real.sq_sqrt (by positivity)]

theorem radius_sq {g : Gain} (hg : g ∈ disk) : radius g ^ 2 = 1 - (g.1^2+g.2^2) :=
  Real.sq_sqrt (sub_nonneg.mpr (show g.1^2+g.2^2 < 1 from hg).le)

theorem denom_pos (g : Gain) : 0 < denom g := by
  unfold denom radius
  positivity

private theorem radius_sub_one {g : Gain} (hg : g ∈ disk) :
    radius g - 1 = -(g.1^2+g.2^2) / denom g := by
  rw [eq_div_iff (denom_pos g).ne']
  unfold denom
  nlinarith only [radius_sq hg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

abbrev Source (E : Type*) := E × (E × E)

private local instance : NormedSpace ℝ ℝ := NormedField.toNormedSpace
private local instance : NormedAddCommGroup (Source E →L[ℝ] E×E) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Source E →L[ℝ] E×E) :=
  ContinuousLinearMap.toNormedSpace

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem channelNoise_closed_form {g : Gain} (hg : g ∈ disk) (z : E×E) :
    channelNoise g.1 g.2 z =
      (coeff11 g • z.1 + coeff12 g • z.2, coeff12 g • z.1 + coeff22 g • z.2) := by
  rw [channelNoise_apply_coeffs]
  let c := rowCos g.1 g.2
  let d := rowSin g.1 g.2
  let b := gainNorm g.1 g.2
  let s := radius g
  have hB : b^2 = g.1^2+g.2^2 := Real.sq_sqrt (by positivity)
  have hu : c^2+d^2 = 1 := row_unit g.1 g.2
  have hc : c*b = g.1 := (gain_components g.1 g.2).1
  have hd : d*b = g.2 := (gain_components g.1 g.2).2
  have hs : s - 1 = -(b^2)/denom g := by rw [hB]; exact radius_sub_one hg
  have h11 : c^2*s+d^2=coeff11 g := by
    unfold coeff11
    rw [← hc, mul_pow]
    calc
      _ = c^2 * (s-1)+(c^2+d^2) := by ring
      _ = 1 + -(c^2*b^2)/denom g := by rw [hu, hs]; ring
      _ = _ := by ring
  have h12 : c*d*(s-1)=coeff12 g := by
    unfold coeff12
    rw [← hc, ← hd, hs]
    ring
  have h22 : d^2*s+c^2=coeff22 g := by
    unfold coeff22
    rw [← hd, mul_pow]
    calc
      _ = d^2 * (s-1)+(c^2+d^2) := by ring
      _ = _ := by rw [hu, hs]; ring
  change ( (c^2 * noiseScale g.1 g.2 + d^2) • z.1 + (c*d*(noiseScale g.1 g.2-1)) • z.2,
    (c*d*(noiseScale g.1 g.2-1)) • z.1 + (d^2*noiseScale g.1 g.2+c^2) • z.2) = _
  rw [← radius_eq_scale, h11, h12, h22]

/-- The actual linear operator on the centered latent and two standard
Gaussian noises, in coordinates smooth at zero gain. -/
def gainOperator (r : ℝ) (g : Gain) : Source E →L[ℝ] E×E :=
  let A := ContinuousLinearMap.fst ℝ E (E×E)
  let Z := ContinuousLinearMap.snd ℝ E (E×E)
  let Z₁ := (ContinuousLinearMap.fst ℝ E E).comp Z
  let Z₂ := (ContinuousLinearMap.snd ℝ E E).comp Z
  let I₁ := ContinuousLinearMap.inl ℝ E E
  let I₂ := ContinuousLinearMap.inr ℝ E E
  (g.1/r) • I₁.comp A + (g.2/r) • I₂.comp A +
    coeff11 g • I₁.comp Z₁ + coeff12 g • (I₁.comp Z₂ + I₂.comp Z₁) + coeff22 g • I₂.comp Z₂

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gainOperator_point (r : ℝ) (g : Gain) (q : Source E) :
    gainOperator r g q =
      ((g.1/r) • q.1 + (coeff11 g • q.2.1 + coeff12 g • q.2.2),
       (g.2/r) • q.1 + (coeff12 g • q.2.1 + coeff22 g • q.2.2)) := by
  simp [gainOperator, add_assoc]

theorem pair_marginal_gainOperator (μ : Measure E) (x : E) (r : ℝ) {g : Gain}
    (hg : g ∈ disk) :
    (pairObservationJoint μ x r g.1 g.2).fst =
      ((posterior μ r x).prod ((stdGaussian E).prod (stdGaussian E))).map
        (fun q => gainOperator r g (q.1-x,q.2)) := by
  unfold pairObservationJoint Measure.fst
  rw [Measure.map_map measurable_fst (by unfold channelNoise; fun_prop)]
  congr 1
  funext a
  rw [Function.comp_apply, gainOperator_point, channelNoise_closed_form hg]
  rfl

private theorem contDiffOn_radius : ContDiffOn ℝ 1 radius disk := by
  unfold radius
  exact ((contDiff_const.sub ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))).contDiffOn).sqrt
    (fun g hg => (sub_pos.mpr hg).ne')

private theorem contDiffOn_denom : ContDiffOn ℝ 1 denom disk :=
  contDiff_const.contDiffOn.add contDiffOn_radius

private theorem contDiffOn_coeff11 : ContDiffOn ℝ 1 coeff11 disk :=
  contDiff_const.contDiffOn.sub ((contDiff_fst.pow 2).contDiffOn.div contDiffOn_denom
    (fun g _ => (denom_pos g).ne'))

private theorem contDiffOn_coeff12 : ContDiffOn ℝ 1 coeff12 disk :=
  ((contDiff_fst.mul contDiff_snd).neg.contDiffOn).div contDiffOn_denom
    (fun g _ => (denom_pos g).ne')

private theorem contDiffOn_coeff22 : ContDiffOn ℝ 1 coeff22 disk :=
  contDiff_const.contDiffOn.sub ((contDiff_snd.pow 2).contDiffOn.div contDiffOn_denom
    (fun g _ => (denom_pos g).ne'))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem contDiffOn_smulOp {f : Gain → ℝ} (hf : ContDiffOn ℝ 1 f disk)
    (A : Source E →L[ℝ] E×E) : ContDiffOn ℝ 1 (fun g => f g • A) disk := by
  let M : ℝ →L[ℝ] (Source E →L[ℝ] E×E) := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  exact M.contDiff.comp_contDiffOn hf

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gainOperator_contDiffOn (r : ℝ) : ContDiffOn ℝ 1 (gainOperator (E:=E) r) disk := by
  unfold gainOperator
  dsimp only
  exact ((((contDiffOn_smulOp (contDiff_fst.div_const r).contDiffOn _).add
    (contDiffOn_smulOp (contDiff_snd.div_const r).contDiffOn _)).add
    (contDiffOn_smulOp contDiffOn_coeff11 _)).add
    (contDiffOn_smulOp contDiffOn_coeff12 _)).add
    (contDiffOn_smulOp contDiffOn_coeff22 _)


section JointTest

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : Type*} [MeasurableSpace A]

private local instance : NormedAddCommGroup (V →L[ℝ] W) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (V →L[ℝ] W) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (Gain →L[ℝ] (V →L[ℝ] W)) :=
  ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (Gain →L[ℝ] (V →L[ℝ] W)) :=
  ContinuousLinearMap.toNormedSpace

/-- A C¹ operator family differentiates a bounded C¹ test against any
integrable input. Uniform local domination is by the actual input norm. -/
private theorem integral_operator_family_hasFDerivAt
    (μ : Measure A) [IsProbabilityMeasure μ] (Z : A → V) (hZ : Integrable Z μ)
    (P : Gain → V →L[ℝ] W) (hP : ContDiffOn ℝ 1 P disk) {g : Gain} (hg : g ∈ disk)
    (φ : W → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    Integrable (fun a => (fderiv ℝ φ (P g (Z a))).comp
      ((ContinuousLinearMap.apply ℝ W (Z a)).comp (fderiv ℝ P g))) μ ∧
    HasFDerivAt
      (fun w => ∫ a, φ (P w (Z a)) ∂μ)
      (∫ a, (fderiv ℝ φ (P g (Z a))).comp
        ((ContinuousLinearMap.apply ℝ W (Z a)).comp (fderiv ℝ P g)) ∂μ) g := by
  let D := fderiv ℝ P
  let T := fun w a => φ (P w (Z a))
  let T' := fun w a => (fderiv ℝ φ (P w (Z a))).comp
    ((ContinuousLinearMap.apply ℝ W (Z a)).comp (D w))
  have hφ' := (contDiff_one_iff_fderiv.mp hφ).2
  have hD : ContinuousAt D g :=
    (hP.continuousOn_fderiv_of_isOpen disk_open (by norm_num) g hg).continuousAt
      (disk_open.mem_nhds hg)
  let K := ‖D g‖ + 1
  let S := {b | b ∈ disk ∧ ‖D b‖ < K}
  have hbK : ∀ᶠ w : Gain in nhds g, ‖D w‖ < K := hD.norm.eventually_lt continuousAt_const (by linarith)
  have hS : S ∈ nhds g := Filter.inter_mem (disk_open.mem_nhds hg) hbK
  have hTm (w : Gain) : AEStronglyMeasurable (T w) μ :=
    hφ.continuous.comp_aestronglyMeasurable ((P w).continuous.comp_aestronglyMeasurable hZ.1)
  have hTc (w : Gain) : Continuous (fun z : V =>
      (fderiv ℝ φ (P w z)).comp ((ContinuousLinearMap.apply ℝ W z).comp (D w))) :=
    (hφ'.comp (P w).continuous).clm_comp
      ((ContinuousLinearMap.apply ℝ W).continuous.clm_comp continuous_const)
  have hT'm (w : Gain) : AEStronglyMeasurable (T' w) μ :=
    (hTc w).comp_aestronglyMeasurable hZ.1
  have hTi : Integrable (T g) μ :=
    Integrable.of_bound (hTm g) B (Filter.Eventually.of_forall fun _ => hB _)
  have heval (z : V) : ‖ContinuousLinearMap.apply ℝ W z‖ ≤ ‖z‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro L
    rw [ContinuousLinearMap.apply_apply]
    exact ((L.le_opNorm z).trans_eq (mul_comm _ _))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hbound (a : A) (b : Gain) (hb : b ∈ S) : ‖T' b a‖ ≤ C * K * ‖Z a‖ := by
    let G := ContinuousLinearMap.apply ℝ W (Z a)
    have hb' : ‖D b‖ ≤ K := hb.2.le
    have hprod : ‖G.comp (D b)‖ ≤ ‖Z a‖ * K :=
      (G.opNorm_comp_le (D b)).trans (mul_le_mul (heval _) hb' (norm_nonneg _) (norm_nonneg _))
    change ‖(fderiv ℝ φ (P b (Z a))).comp (G.comp (D b))‖ ≤ _
    exact (((fderiv ℝ φ (P b (Z a))).opNorm_comp_le _).trans
      (mul_le_mul (hC _) hprod (norm_nonneg _) hC0)).trans_eq (by ring)
  have hdiff (a : A) (b : Gain) (hb : b ∈ S) :
      HasFDerivAt (fun t => T t a) (T' b a) b := by
    have hd := ((hP.contDiffAt (disk_open.mem_nhds hb.1)).differentiableAt (by norm_num)).hasFDerivAt
    exact ((contDiff_one_iff_fderiv.mp hφ).1 _).hasFDerivAt.comp b
      ((ContinuousLinearMap.apply ℝ W (Z a)).hasFDerivAt.comp b hd)
  refine ⟨(hZ.norm.const_mul (C*K)).mono' (hT'm g)
    (Filter.Eventually.of_forall fun a => hbound a g ⟨hg, by linarith⟩), ?_⟩
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ)
    (F := T) (F' := T') (bound := fun a => C*K*‖Z a‖) hS
    (Filter.Eventually.of_forall hTm) hTi (hT'm g) (Filter.Eventually.of_forall hbound)
    (hZ.norm.const_mul (C*K)) (Filter.Eventually.of_forall hdiff)

end JointTest

private theorem source_centered_integrable (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) :
    Integrable (fun q : Source E => (q.1-x,q.2))
      ((posterior μ r x).prod ((stdGaussian E).prod (stdGaussian E))) := by
  let p := posterior μ r x
  let γ := stdGaussian E
  let source := p.prod (γ.prod γ)
  have hP := PosteriorMoments.position_memLp μ hr x
  have : IsProbabilityMeasure p := hP.1
  have hA : Integrable (fun a : E => a-x) source.fst := by
    change Integrable _ (p.prod (γ.prod γ)).fst
    rw [Measure.fst_prod]
    have hi : Integrable (fun a : E => a) p := hP.2.integrable (by norm_num)
    exact hi.sub (integrable_const x)
  have hG : Integrable (id : E×E → E×E) source.snd := by
    change Integrable _ (p.prod (γ.prod γ)).snd
    rw [Measure.snd_prod]
    have hi : Integrable (id : E → E) γ := IsGaussian.integrable_id
    have h₁ : Integrable (id : E → E) ((γ.prod γ).fst) := by rwa [Measure.fst_prod]
    have h₂ : Integrable (id : E → E) ((γ.prod γ).snd) := by rwa [Measure.snd_prod]
    exact (h₁.comp_measurable measurable_fst).prodMk (h₂.comp_measurable measurable_snd)
  exact (hA.comp_measurable measurable_fst).prodMk (hG.comp_measurable measurable_snd)

noncomputable def gainTest (μ : Measure E) (x : E) (r : ℝ) (φ : E×E → ℝ) (g : Gain) : ℝ :=
  ∫ z, φ z ∂(pairObservationJoint μ x r g.1 g.2).fst

/-- Genuine joint Fréchet derivative of an actual two-row gain-law test
expectation, throughout the open gain disk. No polar coordinate is used. -/
theorem gainTest_hasFDerivAt (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) {g : Gain} (hg : g ∈ disk) (φ : E×E → ℝ)
    (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    let p := posterior μ r x
    let Γ := (stdGaussian E).prod (stdGaussian E)
    let Z := fun q : Source E => (q.1-x,q.2)
    HasFDerivAt (gainTest μ x r φ)
      (∫ q, (fderiv ℝ φ (gainOperator r g (Z q))).comp
        ((ContinuousLinearMap.apply ℝ (E×E) (Z q)).comp (fderiv ℝ (gainOperator r) g)) ∂p.prod Γ) g := by
  intro p Γ Z
  have : IsProbabilityMeasure p := (PosteriorMoments.position_memLp μ hr x).1
  have hD := integral_operator_family_hasFDerivAt (p.prod Γ) Z
    (source_centered_integrable μ x hr) (gainOperator (E:=E) r) (gainOperator_contDiffOn r) hg φ hφ hB hC
  apply hD.2.congr_of_eventuallyEq
  filter_upwards [disk_open.mem_nhds hg] with w hw
  rw [gainTest, pair_marginal_gainOperator μ x r hw]
  exact integral_map (by fun_prop) hφ.continuous.stronglyMeasurable.aestronglyMeasurable

theorem differentiableAt_gainTest (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r : ℝ} (hr : 0 < r) {g : Gain} (hg : g ∈ disk) (φ : E×E → ℝ)
    (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C) :
    DifferentiableAt ℝ (gainTest μ x r φ) g :=
  (gainTest_hasFDerivAt μ x hr hg φ hφ hB hC).differentiableAt


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem hasFDerivAt_smulOp {f : Gain → ℝ} {D : Gain →L[ℝ] ℝ} {g : Gain}
    (hf : HasFDerivAt f D g) (A : Source E →L[ℝ] E×E) :
    HasFDerivAt (fun g => f g • A) (((ContinuousLinearMap.id ℝ ℝ).smulRight A).comp D) g :=
  (((ContinuousLinearMap.id ℝ ℝ).smulRight A).hasFDerivAt.comp g hf)

private theorem zero_mem_disk : (0 : Gain) ∈ disk := by dsimp [disk]; norm_num

private theorem inverse_denom_diff_zero : DifferentiableAt ℝ (fun g => (denom g)⁻¹) (0 : Gain) :=
  ((contDiffOn_denom.inv (fun g _ => (denom_pos g).ne')).contDiffAt
    (disk_open.mem_nhds zero_mem_disk)).differentiableAt (by norm_num)

private theorem coeff11_hasFDerivAt_zero : HasFDerivAt coeff11 (0 : Gain→L[ℝ]ℝ) 0 := by
  have h := (hasFDerivAt_fst (p := (0 : Gain)) (𝕜 := ℝ)).pow 2
  have h1 : HasFDerivAt (fun g : Gain => g.1^2) (0 : Gain→L[ℝ]ℝ) (0:Gain) := by simpa using h
  have h2 := h1.mul inverse_denom_diff_zero.hasFDerivAt
  unfold coeff11
  simp only [div_eq_mul_inv]
  change HasFDerivAt ((fun _ : Gain => (1:ℝ)) - (fun g : Gain => g.1^2) * (fun g => (denom g)⁻¹)) _ _
  simpa using (hasFDerivAt_const (1:ℝ) (0:Gain)).sub h2

private theorem coeff12_hasFDerivAt_zero : HasFDerivAt coeff12 (0 : Gain→L[ℝ]ℝ) 0 := by
  have h := (hasFDerivAt_fst (p := (0 : Gain)) (𝕜 := ℝ)).mul (hasFDerivAt_snd (p := (0 : Gain)))
  have h1 : HasFDerivAt (fun g : Gain => -(g.1*g.2)) (0 : Gain→L[ℝ]ℝ) (0:Gain) := by
    change HasFDerivAt (-((Prod.fst : Gain→ℝ) * Prod.snd)) _ _
    simpa using h.neg
  unfold coeff12
  simp only [div_eq_mul_inv]
  change HasFDerivAt ((fun g : Gain => -(g.1*g.2)) * (fun g => (denom g)⁻¹)) _ _
  simpa using h1.mul inverse_denom_diff_zero.hasFDerivAt

private theorem coeff22_hasFDerivAt_zero : HasFDerivAt coeff22 (0 : Gain→L[ℝ]ℝ) 0 := by
  have h := (hasFDerivAt_snd (p := (0 : Gain)) (𝕜 := ℝ)).pow 2
  have h1 : HasFDerivAt (fun g : Gain => g.2^2) (0 : Gain→L[ℝ]ℝ) (0:Gain) := by simpa using h
  have h2 := h1.mul inverse_denom_diff_zero.hasFDerivAt
  unfold coeff22
  simp only [div_eq_mul_inv]
  change HasFDerivAt ((fun _ : Gain => (1:ℝ)) - (fun g : Gain => g.2^2) * (fun g => (denom g)⁻¹)) _ _
  simpa using (hasFDerivAt_const (1:ℝ) (0:Gain)).sub h2

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
def gainOperatorLinearPart (r : ℝ) : Gain →L[ℝ] (Source E →L[ℝ] E×E) :=
  let A := ContinuousLinearMap.fst ℝ E (E×E)
  let J₁ := (ContinuousLinearMap.inl ℝ E E).comp A
  let J₂ := (ContinuousLinearMap.inr ℝ E E).comp A
  ((ContinuousLinearMap.id ℝ ℝ).smulRight J₁).comp ((1/r) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
    ((ContinuousLinearMap.id ℝ ℝ).smulRight J₂).comp ((1/r) • ContinuousLinearMap.snd ℝ ℝ ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gainOperator_hasFDerivAt_zero (r : ℝ) :
    HasFDerivAt (gainOperator (E:=E) r) (gainOperatorLinearPart r) 0 := by
  let A := ContinuousLinearMap.fst ℝ E (E×E)
  let Z := ContinuousLinearMap.snd ℝ E (E×E)
  let Z₁ := (ContinuousLinearMap.fst ℝ E E).comp Z
  let Z₂ := (ContinuousLinearMap.snd ℝ E E).comp Z
  let I₁ := ContinuousLinearMap.inl ℝ E E
  let I₂ := ContinuousLinearMap.inr ℝ E E
  have h1 : HasFDerivAt (fun g : Gain => g.1/r) ((1/r) • ContinuousLinearMap.fst ℝ ℝ ℝ) 0 := by
    simpa [div_eq_mul_inv, mul_comm] using (hasFDerivAt_fst (p := (0 : Gain)) (𝕜 := ℝ)).const_mul r⁻¹
  have h2 : HasFDerivAt (fun g : Gain => g.2/r) ((1/r) • ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
    simpa [div_eq_mul_inv, mul_comm] using (hasFDerivAt_snd (p := (0 : Gain)) (𝕜 := ℝ)).const_mul r⁻¹
  have h := ((((hasFDerivAt_smulOp h1 (I₁.comp A)).add
    (hasFDerivAt_smulOp h2 (I₂.comp A))).add
    (hasFDerivAt_smulOp coeff11_hasFDerivAt_zero (I₁.comp Z₁))).add
    (hasFDerivAt_smulOp coeff12_hasFDerivAt_zero (I₁.comp Z₂ + I₂.comp Z₁))).add
    (hasFDerivAt_smulOp coeff22_hasFDerivAt_zero (I₂.comp Z₂))
  change HasFDerivAt
    (((((fun g : Gain => (g.1/r) • I₁.comp A) + (fun g => (g.2/r) • I₂.comp A)) +
      (fun g => coeff11 g • I₁.comp Z₁)) +
      (fun g => coeff12 g • (I₁.comp Z₂ + I₂.comp Z₁))) +
      (fun g => coeff22 g • I₂.comp Z₂)) _ _
  simpa [gainOperatorLinearPart,A,I₁,I₂] using h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gainOperatorLinearPart_point (r : ℝ) (v : Gain) (q : Source E) :
    gainOperatorLinearPart r v q = ((v.1/r) • q.1,(v.2/r) • q.1) := by
  simp [gainOperatorLinearPart, smul_smul, div_eq_mul_inv, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem gainOperator_zero_point (r : ℝ) (q : Source E) :
    gainOperator r (0:Gain) q = q.2 := by
  rw [gainOperator_point]
  simp [coeff11, coeff12, coeff22]


/-- The weak derivative along any differentiable gain path through a
nonzero base gain. The output is expressed in the radial/tangential frame:
the exact two integrals from the previously proved generators are combined
by the two components of the path velocity. -/
theorem gainPath_weak_nonzero {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1) (hb0 : b ≠ 0)
    (c d : ℝ) (h : c^2+d^2=1)
    (φ : E×E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (G : ℝ → Gain) {t : ℝ} {v : Gain}
    (hG : HasDerivAt G v t) (hbase : G t = (b*c,b*d)) :
    let μ := gibbs F
    let s := gainScale b
    let γ := stdGaussian E
    let J := (linearObservationJoint μ x r b s).fst
    let Q := fun z => meanForce μ F (r*s) (shiftedCenter x r b z)
    HasDerivAt (fun t => gainTest μ x r φ (G t))
      ((c*v.1+d*v.2) *
        (∫ z, ∫ w, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (-r • Q z,0)) ∂γ ∂J) +
       ((c*v.2-d*v.1)/b) *
        (∫ w, ∫ z, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (0,b • (-r • Q z))) ∂J ∂γ)) t := by
  intro μ s γ J Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  let g := (b*c,b*d)
  have hDisk : g ∈ disk := by
    change (b*c)^2+(b*d)^2 < 1
    have he : (b*c)^2+(b*d)^2=b^2 := by linear_combination b^2*h
    rwa [he]
  let D := fderiv ℝ (gainTest μ x r φ) g
  have hD : HasFDerivAt (gainTest μ x r φ) D g :=
    (differentiableAt_gainTest μ x hr hDisk φ hφ hB hC).hasFDerivAt
  have hRadP : HasDerivAt (fun t : ℝ => (t*c,t*d)) (c,d) b := by
    simpa using ((hasDerivAt_id b).mul_const c).prodMk ((hasDerivAt_id b).mul_const d)
  have hRad := hD.comp_hasDerivAt b hRadP
  have hRad' := radial_gain_weak_velocity hF hL hZ x hr hb c d h φ hφ hB hC
  change HasDerivAt (fun t : ℝ => gainTest μ x r φ (t*c,t*d)) _ _ at hRad hRad'
  have hrEq : D (c,d) =
      ∫ z, ∫ w, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (-r • Q z,0)) ∂γ ∂J :=
    hRad.deriv.symm.trans hRad'.deriv
  let A := fun t : ℝ => (b*angularCos c d t,b*angularSin c d t)
  let w : Gain := (-b*d,b*c)
  have hA0 : A 0 = g := by simp [A,g,angularCos,angularSin]
  have hAP : HasDerivAt A w 0 := by
    have hcs := ((Real.hasDerivAt_cos 0).const_mul c).sub ((Real.hasDerivAt_sin 0).const_mul d)
    have hsn := ((Real.hasDerivAt_cos 0).const_mul d).add ((Real.hasDerivAt_sin 0).const_mul c)
    simpa [A,w,angularCos,angularSin, mul_neg] using
      (hcs.const_mul b).prodMk (hsn.const_mul b)
  have hAng := hD.comp_hasDerivAt_of_eq 0 hAP hA0.symm
  have hAng' := angular_gain_weak_velocity hF hL hZ x hr hb c d h φ hφ hB hC
  change HasDerivAt (fun t : ℝ => gainTest μ x r φ (A t)) _ _ at hAng hAng'
  have haEq : D w =
      ∫ w, ∫ z, fderiv ℝ φ (rotate c d (z,w)) (rotate c d (0,b • (-r • Q z))) ∂J ∂γ :=
    hAng.deriv.symm.trans hAng'.deriv
  have heq : v = (c*v.1+d*v.2) • ((c,d) : Gain) + ((c*v.2-d*v.1)/b) • w := by
    apply Prod.ext
    · change v.1 = (c*v.1+d*v.2)*c + ((c*v.2-d*v.1)/b)*(-b*d)
      field_simp [hb0]
      linear_combination (-v.1)*h
    · change v.2 = (c*v.1+d*v.2)*d + ((c*v.2-d*v.1)/b)*(b*c)
      field_simp [hb0]
      linear_combination (-v.2)*h
  have hOut := hD.comp_hasDerivAt_of_eq t hG hbase.symm
  change HasDerivAt (fun t => gainTest μ x r φ (G t)) (D v) t at hOut
  nth_rw 1 [heq] at hOut
  rw [map_add, map_smul, map_smul, hrEq, haEq] at hOut
  exact hOut


/-- At zero gain the noise derivative vanishes. Averaging the remaining
linear latent velocity under the original posterior gives the exact
nonpolar value of the two-row weak generator. -/
theorem gainPath_weak_zero {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r)
    (φ : E×E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (G : ℝ → Gain) {t : ℝ} {v : Gain}
    (hG : HasDerivAt G v t) (hbase : G t = 0) :
    let μ := gibbs F
    let γ := stdGaussian E
    let Q₀ := meanForce μ F r x
    HasDerivAt (fun t => gainTest μ x r φ (G t))
      (∫ z, fderiv ℝ φ z (v.1 • (-r • Q₀),v.2 • (-r • Q₀)) ∂γ.prod γ) t := by
  intro μ γ Q₀
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  let p := posterior μ r x
  let Γ := γ.prod γ
  let Z := fun q : Source E => (q.1-x,q.2)
  let O := gainOperator (E:=E) r
  let D := fderiv ℝ O (0:Gain)
  let K := fun q : Source E =>
    (fderiv ℝ φ (O 0 (Z q))).comp ((ContinuousLinearMap.apply ℝ (E×E) (Z q)).comp D)
  have hD := gainTest_hasFDerivAt μ x hr zero_mem_disk φ hφ hB hC
  have hraw := hD.comp_hasDerivAt_of_eq t hG hbase.symm
  have : IsProbabilityMeasure p := (PosteriorMoments.position_memLp μ hr x).1
  have hKi : Integrable K (p.prod Γ) := (integral_operator_family_hasFDerivAt
    (p.prod Γ) Z (source_centered_integrable μ x hr) O (gainOperator_contDiffOn r)
    zero_mem_disk φ hφ hB hC).1
  let eval := ContinuousLinearMap.apply ℝ ℝ v
  have heval : eval (∫ q, K q ∂p.prod Γ) = ∫ q, K q v ∂p.prod Γ :=
    (eval.integral_comp_comm hKi).symm
  have hmu : (∫ a, (1/r) • (a-x) ∂p) = -r • Q₀ := by
    simpa [p, Q₀, gainScale, shiftedPosteriorKernel_apply, conditionalVelocityIntegrand, shiftedCenter] using
      scalar_gain_velocity_posterior hF hL hZ x hr (show (0:ℝ)^2 < 1 by norm_num) (0:E)
  let M := fun z : E×E => (fderiv ℝ φ z).comp
    ( (v.1 • ContinuousLinearMap.inl ℝ E E) + (v.2 • ContinuousLinearMap.inr ℝ E E) )
  have hM (z : E×E) (u : E) : M z u = fderiv ℝ φ z (v.1 • u,v.2 • u) := by
    unfold M
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply]
    congr 1
    simp
  have hMark : (fun q : Source E => K q v) =
      (fun q => M q.2 ((1/r) • (q.1-x))) := by
    funext q
    unfold K D O
    rw [(gainOperator_hasFDerivAt_zero (E:=E) r).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, gainOperator_zero_point,
      gainOperatorLinearPart_point]
    rw [hM]
    simp only [Z, smul_smul, div_eq_mul_inv, one_mul]
  have hI : Integrable (fun q : Source E => K q v) (p.prod Γ) := eval.integrable_comp hKi
  have hRewrite : (∫ q, K q v ∂p.prod Γ) =
      ∫ z, fderiv ℝ φ z (v.1 • (-r • Q₀),v.2 • (-r • Q₀)) ∂Γ := by
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae
    filter_upwards with z
    have hi : Integrable (fun a : E => (1/r) • (a-x)) p := by
      have hp := PosteriorMoments.position_memLp μ hr x
      have : IsProbabilityMeasure (posterior μ r x) := hp.1
      have hi' : Integrable (fun a : E => a) p := hp.2.integrable (by norm_num)
      exact (hi'.sub (integrable_const x)).smul _
    calc
      _ = ∫ a, M z ((1/r) • (a-x)) ∂p := integral_congr_ae
        (Filter.Eventually.of_forall fun a => congrFun hMark (a,z))
      _ = _ := by rw [(M z).integral_comp_comm hi, hmu, hM]
  change HasDerivAt _ (eval (∫ q, K q ∂p.prod Γ)) t at hraw
  rwa [heval, hRewrite] at hraw


/-- Force at the posterior center and reduced radius of the actual two-row
observation, as a function of the observed coordinates. -/
noncomputable def pairForce (μ : Measure E) (F : E → ℝ) (r : ℝ) (x : E)
    (g : Gain) (z : E×E) : E :=
  meanForce μ F (r*radius g) (x + r • (g.1 • z.1 + g.2 • z.2))

private theorem scalarMeanForce_integrable (μ : Measure E) [IsProbabilityMeasure μ]
    (F : E → ℝ) {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1) :
    let s := gainScale b
    Integrable (fun z => meanForce μ F (r*s) (shiftedCenter x r b z))
      (linearObservationJoint μ x r b s).fst := by
  intro s
  let p := posterior μ r x
  have hp := PosteriorMoments.position_memLp μ hr x
  have : IsProbabilityMeasure p := hp.1
  have hXi : Integrable (id : E → E) p := hp.2.integrable (by norm_num)
  have hFi : Integrable (gradient F) p := by
    refine ((hXi.norm.const_mul (L:ℝ)).add (integrable_const ‖gradient F 0‖)).mono'
      hL.continuous.stronglyMeasurable.aestronglyMeasurable ?_
    filter_upwards with a
    have h := hL.norm_sub_le a 0
    rw [sub_zero] at h
    change ‖gradient F a‖ ≤ (L:ℝ)*‖a‖ + ‖gradient F 0‖
    exact (norm_le_norm_sub_add (gradient F a) (gradient F 0)).trans (add_le_add h le_rfl)
  let J := (linearObservationJoint μ x r b s).fst
  let κ := shiftedPosteriorKernel μ x r b s
  have hs := gainScale_pos hb
  have hs2 := gainScale_sq hb
  have hvar : s^2+b^2=1 := by dsimp [s]; linarith
  have : IsProbabilityMeasure (linearObservationJoint μ x r b s) :=
    scalarObservation_probability μ x hr b s
  have : IsMarkovKernel κ := shiftedPosteriorKernel_markov μ x b hr hs
  have hJ : linearObservationJoint μ x r b s = J ⊗ₘ κ := by
    change _ = (linearObservationJoint μ x r b s).fst ⊗ₘ _
    rw [linearObservation_marginal μ x b hr hs hvar]
    exact linearObservationJoint_factorizes μ x b hr hs hvar
  have hI : Integrable (gradient F) (J ⊗ₘ κ).snd := by
    rw [← hJ, scalarObservation_snd]
    exact hFi
  have hEq : kernelMean κ (gradient F) = fun z => meanForce μ F (r*s) (shiftedCenter x r b z) := by
    funext z
    unfold kernelMean meanForce κ
    rw [shiftedPosteriorKernel_apply]
  rw [← hEq]
  exact kernelMean_integrable J κ hI

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem frame_gain_projection (b c d : ℝ) (h : c^2+d^2=1) (z : E×E) :
    (b*c) • (rotate c d z).1 + (b*d) • (rotate c d z).2 = b • z.1 := by
  simp only [rotate_point, smul_sub, smul_add, smul_smul]
  have hb : b = b*c*c+b*d*d := by linear_combination -(b)*h
  calc
    _ = (b*c*c+b*d*d) • z.1 := by module
    _ = _ := by rw [← hb]

omit [BorelSpace E] in
private theorem pairForce_frame (μ : Measure E) (F : E → ℝ) (r : ℝ) (x : E)
    (b c d : ℝ) (h : c^2+d^2=1) (z : E×E) :
    pairForce μ F r x (b*c,b*d) (rotate c d z) =
      meanForce μ F (r*gainScale b) (shiftedCenter x r b z.1) := by
  have hb : (b*c)^2+(b*d)^2=b^2 := by linear_combination b^2*h
  have hrad : radius (b*c,b*d) = gainScale b := by unfold radius gainScale; rw [hb]
  unfold pairForce shiftedCenter
  rw [hrad, frame_gain_projection b c d h, smul_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem gain_velocity_frame_decompose (b : ℝ) (hb : b ≠ 0) (c d : ℝ)
    (h : c^2+d^2=1) (v : Gain) (u : E) :
    (v.1 • u,v.2 • u) =
      (c*v.1+d*v.2) • rotate c d (u,0) + ((c*v.2-d*v.1)/b) • rotate c d (0,b • u) := by
  have he : v = (c*v.1+d*v.2) • ((c,d) : Gain) + ((c*v.2-d*v.1)/b) • (-b*d,b*c) := by
    apply Prod.ext
    · change v.1 = (c*v.1+d*v.2)*c + ((c*v.2-d*v.1)/b)*(-b*d)
      field_simp [hb]
      linear_combination (-v.1)*h
    · change v.2 = (c*v.1+d*v.2)*d + ((c*v.2-d*v.1)/b)*(b*c)
      field_simp [hb]
      linear_combination (-v.2)*h
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  apply Prod.ext
  · convert congrArg (fun a : ℝ => a • u) h1 using 1
    simp [rotate_point]
    module
  · convert congrArg (fun a : ℝ => a • u) h2 using 1
    simp [rotate_point]
    module

/-- Rejoin the radial and tangential derivatives under the actual pair
observation law. This proves the displayed weak generator without claiming
existence, uniqueness, or invertibility of the deterministic flow. -/
theorem gainPath_weak_nonzero_actual {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r b : ℝ} (hr : 0 < r) (hb : b^2 < 1) (hb0 : b ≠ 0)
    (c d : ℝ) (h : c^2+d^2=1)
    (φ : E×E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (G : ℝ → Gain) {t : ℝ} {v : Gain}
    (hG : HasDerivAt G v t) (hbase : G t = (b*c,b*d)) :
    let μ := gibbs F
    let g := (b*c,b*d)
    let ν := (pairObservationJoint μ x r g.1 g.2).fst
    let Q := fun z => -r • pairForce μ F r x g z
    HasDerivAt (fun t => gainTest μ x r φ (G t))
      (∫ z, fderiv ℝ φ z (v.1 • Q z,v.2 • Q z) ∂ν) t := by
  intro μ g ν Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  let s := gainScale b
  let γ := stdGaussian E
  let J := (linearObservationJoint μ x r b s).fst
  let q := fun z => -r • meanForce μ F (r*s) (shiftedCenter x r b z)
  let R := rotate (E:=E) c d
  let e := frame (E:=E) c d h
  let Rad := fun z : E×E => fderiv ℝ φ (R z) (R (q z.1,0))
  let Tang := fun z : E×E => fderiv ℝ φ (R z) (R (0,b • q z.1))
  have : IsProbabilityMeasure (linearObservationJoint μ x r b s) :=
    scalarObservation_probability μ x hr b s
  have hq : Integrable q J :=
    (scalarMeanForce_integrable μ F hL x hr hb).smul (-r)
  have hqp : Integrable (fun z : E×E => q z.1) (J.prod γ) := by
    have hq' : Integrable q (J.prod γ).fst := by rwa [Measure.fst_prod]
    exact hq'.comp_measurable measurable_fst
  have hf := (contDiff_one_iff_fderiv.mp hφ).2
  have ha : AEStronglyMeasurable (fun z => fderiv ℝ φ (R z)) (J.prod γ) :=
    (hf.comp R.continuous).stronglyMeasurable.aestronglyMeasurable
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ φ (0:E×E))).trans (hC (0:E×E))
  have hInt (P : E →L[ℝ] E×E) :
      Integrable (fun z : E×E => fderiv ℝ φ (R z) (P (q z.1))) (J.prod γ) := by
    have hPC : AEStronglyMeasurable (fun z : E×E => P (q z.1)) (J.prod γ) :=
      P.continuous.comp_aestronglyMeasurable hqp.1
    have hEval : Continuous (fun u : ((E×E →L[ℝ] ℝ) × (E×E)) => u.1 u.2) :=
      continuous_fst.clm_apply continuous_snd
    apply (hqp.norm.const_mul (C*‖P‖)).mono' (hEval.comp_aestronglyMeasurable (ha.prodMk hPC))
    filter_upwards with z
    refine ((fderiv ℝ φ (R z)).le_opNorm _).trans ?_
    exact (mul_le_mul (hC _) (P.le_opNorm _) (norm_nonneg _) hC0).trans_eq (by ring)
  have hiRad : Integrable Rad (J.prod γ) :=
    hInt (R.comp (ContinuousLinearMap.inl ℝ E E))
  have hiTang : Integrable Tang (J.prod γ) := by
    simpa only [Tang, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.inr_apply,
      Prod.smul_mk, smul_zero] using hInt (R.comp (b • ContinuousLinearMap.inr ℝ E E))
  have hν : ν = (J.prod γ).map e := radial_observation_eq_map μ x hr hb c d h
  have hqEq (z : E×E) : Q (e z) = q z.1 := by
    have he : e z = R z := rfl
    rw [he]
    change -r • pairForce μ F r x (b*c,b*d) (rotate c d z) = _
    rw [pairForce_frame μ F r x b c d h]
  let α := c*v.1+d*v.2
  let β := (c*v.2-d*v.1)/b
  have hRHS : (∫ z, fderiv ℝ φ z (v.1 • Q z,v.2 • Q z) ∂ν) =
      α * (∫ z, ∫ w, fderiv ℝ φ (R (z,w)) (R (q z,0)) ∂γ ∂J) +
      β * (∫ w, ∫ z, fderiv ℝ φ (R (z,w)) (R (0,b • q z)) ∂J ∂γ) := by
    rw [hν, integral_map_equiv e]
    have heq (z : E×E) : fderiv ℝ φ (e z) (v.1 • Q (e z),v.2 • Q (e z)) =
        (α • Rad + β • Tang) z := by
      rw [hqEq, gain_velocity_frame_decompose b hb0 c d h, map_add, map_smul, map_smul]
      rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
    change (∫ a, (α • Rad) a + (β • Tang) a ∂J.prod γ) = _
    rw [integral_add (hiRad.smul α) (hiTang.smul β)]
    change (∫ a, α * Rad a ∂J.prod γ) + (∫ a, β * Tang a ∂J.prod γ) = _
    rw [integral_const_mul, integral_const_mul, integral_prod _ hiRad, integral_prod_symm _ hiTang]
  rw [hRHS]
  exact gainPath_weak_nonzero hF hL hZ x hr hb hb0 c d h φ hφ hB hC G hG hbase


/-- Eq. (transport)'s weak generator along an arbitrary differentiable
two-row gain path at an interior point, including the zero gain. -/
theorem gainPath_weak_velocity {F : E → ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun a => Real.exp (-F a)) (volume : Measure E))
    (x : E) {r : ℝ} (hr : 0 < r)
    (φ : E×E → ℝ) (hφ : ContDiff ℝ 1 φ) {B C : ℝ}
    (hB : ∀ z, ‖φ z‖ ≤ B) (hC : ∀ z, ‖fderiv ℝ φ z‖ ≤ C)
    (G : ℝ → Gain) {t : ℝ} {v : Gain}
    (hG : HasDerivAt G v t) (hbase : G t ∈ disk) :
    let μ := gibbs F
    let g := G t
    let ν := (pairObservationJoint μ x r g.1 g.2).fst
    let Q := fun z => -r • pairForce μ F r x g z
    HasDerivAt (fun t => gainTest μ x r φ (G t))
      (∫ z, fderiv ℝ φ z (v.1 • Q z,v.2 • Q z) ∂ν) t := by
  intro μ g ν Q
  have : IsProbabilityMeasure μ := gibbs_probability hZ
  by_cases h0 : g = 0
  · have hG0 : G t = 0 := h0
    have hν : ν = (stdGaussian E).prod (stdGaussian E) := by
      unfold ν
      rw [h0]
      change (pairObservationJoint μ x r 0 0).fst = _
      rw [pairObservationJoint_zero_gain μ x hr]
      have := (PosteriorMoments.position_memLp μ hr x).1
      rw [Measure.fst_prod]
    have hQ (z : E × E) : Q z = -r • meanForce μ F r x := by
      unfold Q pairForce
      rw [h0]
      simp [radius]
    simp only [hQ, hν]
    exact gainPath_weak_zero hF hL hZ x hr φ hφ hB hC G hG hG0
  · let b := gainNorm g.1 g.2
    let c := rowCos g.1 g.2
    let d := rowSin g.1 g.2
    have hb2 : b^2 = g.1^2+g.2^2 := Real.sq_sqrt (by positivity)
    have hb : b^2 < 1 := hb2.trans_lt hbase
    have hu : c^2+d^2=1 := row_unit g.1 g.2
    have hg : g = (b*c,b*d) := by
      obtain ⟨hc,hd⟩ := gain_components g.1 g.2
      apply Prod.ext
      · exact hc.symm.trans (mul_comm _ _)
      · exact hd.symm.trans (mul_comm _ _)
    have hb0 : b ≠ 0 := by
      intro hh
      apply h0
      rw [hg,hh,zero_mul,zero_mul]
      rfl
    change HasDerivAt _ (∫ z, fderiv ℝ φ z
      (v.1 • (-r • pairForce μ F r x g z), v.2 • (-r • pairForce μ F r x g z))
      ∂(pairObservationJoint μ x r g.1 g.2).fst) t
    rw [hg]
    exact gainPath_weak_nonzero_actual hF hL hZ x hr hb hb0 c d hu φ hφ hB hC G hG hg

end
end ColdStartV13.GainPath
