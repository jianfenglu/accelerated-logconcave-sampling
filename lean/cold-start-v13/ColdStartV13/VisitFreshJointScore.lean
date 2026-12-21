import ColdStartV13.GainFieldLipschitz
import ColdStartV13.VisitFreshPullback
import ColdStartV13.ClockJacobi
import ColdStartV13.ObservationVelocity
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open scoped NNReal ContDiff
namespace ColdStartV13.VisitFreshJointScore
open VisitFreshPullback GaussianPosterior GaussianConvolution GaussianObservation GibbsCurvature ForceMixing
open private gaussianPDF'_pos forceWeight_pos from ColdStartV13.VisitFreshPullback
open private pos_normalizer from ColdStartV13.GaussianObservation
noncomputable section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem smoothed_eq (μ : Measure E) (t : ℝ) (u : E) :
    smoothedPotential μ t u = -log (prefactor E t * normalizer μ t u) := by
  unfold smoothedPotential prefactor normalizer weight
  simp_rw [norm_sub_rev u]
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem log_prior (u : E) :
    log (gaussianPDF' u) = log (prefactor E 1) - ‖u‖^2/2 := by
  have hpos : 0 < prefactor E 1 := by unfold prefactor; positivity
  unfold gaussianPDF' weight
  rw [Real.log_mul hpos.ne' (exp_pos _).ne',Real.log_exp]
  simp only [sub_zero,one_pow,mul_one]
  ring
omit [FiniteDimensional ℝ E] in
/-- Expand the actual chart RN logarithm at the entering center and tape,
with all Gaussian normalizers canceling, even in dimension zero. -/
theorem chartLog_eq_energy (μ : Measure E) [IsProbabilityMeasure μ]
    (x : E) {r s : ℝ} (g : ℝ) (hr : 0 < r) (hs : 0 < s)
    (Θ : E ≃ᵐ E) (D : E → E→L[ℝ] E) (hD : ∀ a, 0 < (D a).det) (a : E) :
    chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ x r g s y) Θ D a =
      (1/2:ℝ)*(‖Θ a‖^2-‖a‖^2) + smoothedPotential μ (r*s) (shiftedCenter x r g (Θ a)) -
      smoothedPotential μ r x - log (D a).det := by
  have hφ := gaussianPDF'_pos (Θ a)
  have hz := forceWeight_pos μ x hr hs g (Θ a)
  have hdet := (hD a).ne'
  have hc (t : ℝ) (ht : 0 < t) (y : E) : 0 < prefactor E t * normalizer μ t y := by
    exact mul_pos (by unfold prefactor; positivity) (pos_normalizer μ t y)
  unfold chartLog
  rw [log_div (gaussianPDF'_pos a).ne' (mul_ne_zero (mul_ne_zero hφ.ne' hz.ne') hdet),
    log_mul (mul_ne_zero hφ.ne' hz.ne') hdet,log_mul hφ.ne' hz.ne',log_prior,log_prior,
    forceWeight,log_div (hc _ (mul_pos hr hs) _).ne' (hc _ hr _).ne',smoothed_eq,smoothed_eq]
  ring
omit [MeasurableSpace E] [BorelSpace E] in
theorem trace_bound (T : E →L[ℝ] E) :
    |LinearMap.trace ℝ E T.toLinearMap| ≤ Module.finrank ℝ E * ‖T‖ := by
  classical
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  calc
    _ ≤ ∑ i, |(LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap) i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℝ E), ‖T‖ := by
      apply Finset.sum_le_sum
      intro i _
      simp only [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, ContinuousLinearMap.coe_coe]
      calc _ ≤ ‖b i‖*‖T (b i)‖ := abs_real_inner_le_norm _ _
           _ ≤ _ := by simpa only [b.orthonormal.norm_eq_one,one_mul,mul_one] using T.le_opNorm (b i)
    _ = _ := by simp
local notation "P" => (E×E)
/-- Exact mixed center/tape derivative of the actual fresh scalar log density.
The force-difference and output-force sum are precisely the two centered
quantities; the last term is a Jacobian trace, not an assumed score. -/
theorem joint_log_direction {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r s : ℝ} (g : ℝ) (hr : 0<r) (hs : 0<s)
    (θ : E → E ≃ᵐ E) (D : P → E→L[ℝ] E)
    (hD : ∀ z, 0<(D z).det) (z : P) (dθ : P→L[ℝ] E)
    (hθ : HasFDerivAt (fun p : P => θ p.1 p.2) dθ z)
    (dD : P→L[ℝ] (E→L[ℝ]E)) (hdD : HasFDerivAt D dD z)
    (U : E≃L[ℝ]E) (hU : D z = (U : E→L[ℝ]E)) (v : P) :
    let μ := gibbs F
    let T := θ z.1 z.2
    let Q := meanForce μ F (r*s) (shiftedCenter z.1 r g T)
    let Q₀ := meanForce μ F r z.1
    let j := fun p : P => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 r g s y)
      (θ p.1) (fun a => D (p.1,a)) p.2
    fderiv ℝ j z v = inner ℝ (Q-Q₀) v.1 + inner ℝ (T+(r*g) • Q) (dθ v) -
      inner ℝ z.2 v.2 - LinearMap.trace ℝ E (((U.symm : E→L[ℝ] E).comp (dD v)).toLinearMap) := by
  intro μ T Q Q₀ j
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  let ψ := fun p : P => θ p.1 p.2
  let X := ContinuousLinearMap.fst ℝ E E
  let A := ContinuousLinearMap.snd ℝ E E
  have hx : HasFDerivAt (fun p : P => p.1) X z := X.hasFDerivAt
  have ha : HasFDerivAt (fun p : P => p.2) A z := A.hasFDerivAt
  have hc : HasFDerivAt (fun p : P => shiftedCenter p.1 r g (ψ p)) (X+(r*g) • dθ) z :=
    hx.add (hθ.const_smul (r*g))
  let y := shiftedCenter z.1 r g T
  have hf := (smoothedPotential_contDiff μ (mul_pos hr hs)).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)
  have hf₀ := (smoothedPotential_contDiff μ hr).differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)
  let W := smoothedPotential μ (r*s)
  let W₀ := smoothedPotential μ r
  let logD := fun p => log (D p).det
  have hlog : DifferentiableAt ℝ logD z := by
    change DifferentiableAt ℝ (Real.log ∘ (fun B : E→L[ℝ] E => B.det) ∘ D) z
    exact (Real.differentiableAt_log (hD z).ne').comp z ((ClockJacobi.det_differentiable _).comp z hdD.differentiableAt)
  have h1 := (((hθ.norm_sq.sub ha.norm_sq).const_smul (1/2:ℝ)).add
    ((hf y).hasFDerivAt.comp z hc)).sub ((hf₀ z.1).hasFDerivAt.comp z hx)
  have h2 := h1.sub hlog.hasFDerivAt
  have hj : j = fun p => (1/2:ℝ)*(‖ψ p‖^2-‖p.2‖^2) + W (shiftedCenter p.1 r g (ψ p)) -
      W₀ p.1-logD p := funext (fun p => chartLog_eq_energy μ p.1 g hr hs (θ p.1) _
        (fun a => hD (p.1,a)) p.2)
  rw [hj]
  have hg₁ : Q = gradient W y := meanForce_eq_gradient_smoothed hF hL hZ (mul_pos hr hs) y
  have hg₀ : Q₀ = gradient W₀ z.1 := meanForce_eq_gradient_smoothed hF hL hZ hr z.1
  have htr := ClockJacobi.logDet_fderiv_apply hdD U hU (hD z) v
  change fderiv ℝ logD z v = _ at htr
  have he := congrArg (fun e : P →L[ℝ] ℝ => e v) h2.fderiv
  change fderiv ℝ (fun p => (1/2:ℝ)*(‖ψ p‖^2-‖p.2‖^2) + W (shiftedCenter p.1 r g (ψ p)) -
       W₀ p.1-logD p) z v = _ at he
  rw [he]
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,innerSL_apply_apply,
    smul_eq_mul,X,A]
  change _ - fderiv ℝ logD z v = _
  rw [htr,hg₁,hg₀,inner_sub_left,inner_add_left,real_inner_smul_left]
  have h1' (u : E) : fderiv ℝ W y u = inner ℝ (gradient W y) u := inner_gradient_left.symm
  have h0' (u : E) : fderiv ℝ W₀ z.1 u = inner ℝ (gradient W₀ z.1) u := inner_gradient_left.symm
  simp only [two_smul]
  change (1/2:ℝ)*((inner ℝ T (dθ v)+inner ℝ T (dθ v))-(inner ℝ z.2 v.2+inner ℝ z.2 v.2))+ fderiv ℝ W y (v.1+(r*g) • dθ v) -
    fderiv ℝ W₀ z.1 v.1 - _ = _
  rw [h1',h0',inner_add_right,real_inner_smul_right]
  ring
/-- Operator norm on the full center/tape space, not only the tape. Trace
is charged by the actual dimension and local first/second chart jets. -/
theorem joint_log_gradient_cap {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r s : ℝ} (g : ℝ) (hr : 0<r) (hs : 0<s)
    (θ : E → E ≃ᵐ E) (D : P → E→L[ℝ] E)
    (hD : ∀ z, 0<(D z).det) (z : P) (dθ : P→L[ℝ] E)
    (hθ : HasFDerivAt (fun p : P => θ p.1 p.2) dθ z)
    (dD : P→L[ℝ] (E→L[ℝ]E)) (hdD : HasFDerivAt D dD z)
    (U : E≃L[ℝ]E) (hU : D z = (U : E→L[ℝ]E)) :
    let μ := gibbs F
    let T := θ z.1 z.2
    let Q := meanForce μ F (r*s) (shiftedCenter z.1 r g T)
    let Q₀ := meanForce μ F r z.1
    let j := fun p : P => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 r g s y)
      (θ p.1) (fun a => D (p.1,a)) p.2
    ‖fderiv ℝ j z‖ ≤ ‖Q-Q₀‖ + ‖T+(r*g) • Q‖*‖dθ‖ + ‖z.2‖ +
      Module.finrank ℝ E * ‖(U.symm : E→L[ℝ]E)‖ * ‖dD‖ := by
  intro μ T Q Q₀ j
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he := joint_log_direction hF hL hZ g hr hs θ D hD z dθ hθ dD hdD U hU v
  change fderiv ℝ j z v = inner ℝ (Q-Q₀) v.1 + inner ℝ (T+(r*g) • Q) (dθ v) -
      inner ℝ z.2 v.2 - LinearMap.trace ℝ E (((U.symm : E→L[ℝ] E).comp (dD v)).toLinearMap) at he
  let B := ((U.symm : E→L[ℝ] E).comp (dD v))
  have hB : ‖B‖ ≤ ‖(U.symm : E→L[ℝ] E)‖*(‖dD‖*‖v‖) :=
    ((U.symm : E→L[ℝ] E).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (dD.le_opNorm v) (norm_nonneg _))
  have ha : |inner ℝ (Q-Q₀) v.1| ≤ ‖Q-Q₀‖*‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))
  have hb : |inner ℝ (T+(r*g) • Q) (dθ v)| ≤ ‖T+(r*g) • Q‖*(‖dθ‖*‖v‖) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (dθ.le_opNorm _) (norm_nonneg _))
  have hc : |inner ℝ z.2 v.2| ≤ ‖z.2‖*‖v‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le v) (norm_nonneg _))
  have ht := (trace_bound B).trans (mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _))
  rw [Real.norm_eq_abs,he]
  calc
    _ ≤ |inner ℝ (Q-Q₀) v.1| + |inner ℝ (T+(r*g) • Q) (dθ v)| +
       |inner ℝ z.2 v.2| + |LinearMap.trace ℝ E B.toLinearMap| := by
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add (add_le_add ha hb) hc) ht).trans_eq (by ring)
/-- Specialization to the *literal numerical Jacobian* of the scalar
observation chart at each center. No separate field, gradient identity,
or inverse-matrix certificate remains in this estimate. -/
theorem native_joint_gradient_cap {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r s : ℝ} (g : ℝ) (hr : 0<r) (hs : 0<s)
    (θ : E → E ≃ᵐ E) (z : P) :
    let ψ := fun p : P => θ p.1 p.2
    let D := fun p : P => fderiv ℝ (fun a => θ p.1 a) p.2
    let μ := gibbs F
    let Q := meanForce μ F (r*s) (shiftedCenter z.1 r g (ψ z))
    let Q₀ := meanForce μ F r z.1
    let j := fun p : P => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 r g s y)
      (θ p.1) (fun a => fderiv ℝ (fun u => θ p.1 u) a) p.2
    (∀ y, 0<(D y).det) → DifferentiableAt ℝ ψ z → DifferentiableAt ℝ D z →
    ‖fderiv ℝ j z‖ ≤ ‖Q-Q₀‖ + ‖ψ z+(r*g) • Q‖*‖fderiv ℝ ψ z‖ + ‖z.2‖ +
      Module.finrank ℝ E * ‖Ring.inverse (D z)‖ * ‖fderiv ℝ D z‖ := by
  intro ψ D μ Q Q₀ j hD hθ hdD
  let U := ((D z).toLinearMap.equivOfDetNeZero (hD z).ne').toContinuousLinearEquiv
  have he : D z = (U : E→L[ℝ] E) := rfl
  let e : (E→L[ℝ] E)ˣ := ⟨U,U.symm,by ext; simp,by ext; simp⟩
  have he' : (e : E→L[ℝ] E) = D z := he.symm
  have hInv : Ring.inverse (D z) = (U.symm : E→L[ℝ] E) := by rw [←he',Ring.inverse_unit]; rfl
  rw [hInv]
  exact joint_log_gradient_cap hF hL hZ g hr hs θ D hD z _ hθ.hasFDerivAt _ hdD.hasFDerivAt U he
local notation "Op" => (E →L[ℝ] E)
private def trMap : Op →L[ℝ] ℝ :=
  ({ toFun := fun A : Op => LinearMap.trace ℝ E A.toLinearMap
     map_add' := fun A B => (LinearMap.trace ℝ E).map_add A.toLinearMap B.toLinearMap
     map_smul' := fun t A => (LinearMap.trace ℝ E).map_smul t A.toLinearMap } : Op →ₗ[ℝ] ℝ).mkContinuous
     (Module.finrank ℝ E) (fun A => by change ‖LinearMap.trace ℝ E A.toLinearMap‖ ≤ _; exact trace_bound A)
omit [MeasurableSpace E] [BorelSpace E] in
private theorem inverse_jet {P' : Type u} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    (D : P' → Op) {z : P'} (hD : DifferentiableAt ℝ D z) (hpos : 0 < (D z).det) :
    let J := fun x => Ring.inverse (D x)
    HasFDerivAt J ((-ContinuousLinearMap.mulLeftRight ℝ Op (J z) (J z)).comp (fderiv ℝ D z)) z := by
  intro J
  let U := ((D z).toLinearMap.equivOfDetNeZero hpos.ne').toContinuousLinearEquiv
  let e : Opˣ := ⟨U,U.symm,by ext; simp,by ext; simp⟩
  have he : (e:Op) = D z := rfl
  have hi : (↑e⁻¹:Op) = J z := by dsimp [J]; rw [←he,Ring.inverse_unit]
  have h := hasFDerivAt_ringInverse (𝕜:=ℝ) e
  rw [he,hi] at h
  exact h.comp z hD.hasFDerivAt
omit [MeasurableSpace E] [BorelSpace E] in
theorem jacobi_trace_jet {B : Type u} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (D : B → Op) {z : B} (hD : DifferentiableAt ℝ D z)
    (hD₂ : DifferentiableAt ℝ (fderiv ℝ D) z) (hpos : 0<(D z).det) (v w : B) :
    let J := fun x => Ring.inverse (D x)
    let K := fderiv ℝ D z
    let H := fderiv ℝ (fderiv ℝ D) z
    fderiv ℝ (fun p => LinearMap.trace ℝ E (((J p).comp ((fderiv ℝ D p) v)).toLinearMap)) z w =
      LinearMap.trace ℝ E (((J z).comp ((H w) v) -
        ((((J z).comp (K w)).comp (J z)).comp (K v))).toLinearMap) := by
  intro J K H
  have hJ := inverse_jet D hD hpos
  have hK := hD₂.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)
  have hg := hJ.clm_comp hK
  have h := (trMap (E:=E)).hasFDerivAt.comp z hg
  have he := congrArg (fun M : B→L[ℝ] ℝ => M w) h.fderiv
  change fderiv ℝ (fun p => LinearMap.trace ℝ E (((J p).comp ((fderiv ℝ D p) v)).toLinearMap)) z w = _ at he
  rw [he]
  change LinearMap.trace ℝ E ((J z).comp ((K.comp (0 : B→L[ℝ] B) + H.flip v) w) +
       ((-(J z * K w * J z)).comp (K v))).toLinearMap = _
  congr 2
  ext x
  simp [ContinuousLinearMap.comp_apply,sub_eq_add_neg]
private local instance : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (P→L[ℝ] Op) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (P→L[ℝ] Op) := ContinuousLinearMap.toNormedSpace
omit [MeasurableSpace E] [BorelSpace E] in
theorem jacobi_trace_second_bound 
    (J : Op) (K : P→L[ℝ]Op) (H : P→L[ℝ](P→L[ℝ]Op)) (v w : P) :
    |LinearMap.trace ℝ E ((J.comp ((H w) v) - (((J.comp (K w)).comp J).comp (K v))).toLinearMap)| ≤
    (Module.finrank ℝ E)*(‖J‖*‖H‖+‖J‖^2*‖K‖^2)*‖w‖*‖v‖ := by
  have hH : ‖(H w) v‖ ≤ ‖H‖*‖w‖*‖v‖ :=
    ((H w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm w) (norm_nonneg _))
  have h₁ := (J.opNorm_comp_le ((H w) v)).trans (mul_le_mul_of_nonneg_left hH (norm_nonneg _))
  have h₂ := (J.opNorm_comp_le (K w)).trans (mul_le_mul_of_nonneg_left (K.le_opNorm w) (norm_nonneg _))
  have h₃ := ((J.comp (K w)).opNorm_comp_le J).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  have h₄ := (((J.comp (K w)).comp J).opNorm_comp_le (K v)).trans
    (mul_le_mul h₃ (K.le_opNorm v) (norm_nonneg _) (by positivity))
  have h₅ := (norm_sub_le (J.comp ((H w) v)) (((J.comp (K w)).comp J).comp (K v))).trans (add_le_add h₁ h₄)
  exact ((trace_bound _).trans (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg _))).trans_eq (by ring)
/-- Full native second directional expression, including the negative
inverse-Jacobian square term. The data are the actual local chart, smoothed
force, and their derivatives, never a proposed density Hessian estimate. -/
theorem joint_log_second_direction {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r s : ℝ} (g : ℝ) (hr : 0<r) (hs : 0<s)
    (θ : E → E ≃ᵐ E) (D : P → Op) (hD : ∀ z, 0<(D z).det)
    (z v w : P) :
    let μ := gibbs F
    let ψ := fun p : P => θ p.1 p.2
    let Q := fun p : P => meanForce μ F (r*s) (shiftedCenter p.1 r g (ψ p))
    let Q₀ := fun p : P => meanForce μ F r p.1
    let R := fun p : P => ψ p+(r*g) • Q p
    let j := fun p : P => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 r g s y)
      (θ p.1) (fun a => D (p.1,a)) p.2
    let J := Ring.inverse (D z)
    let K := fderiv ℝ D z
    let H := fderiv ℝ (fderiv ℝ D) z
    Differentiable ℝ ψ → Differentiable ℝ D →
    DifferentiableAt ℝ (fderiv ℝ ψ) z → DifferentiableAt ℝ (fderiv ℝ D) z →
    DifferentiableAt ℝ Q z → DifferentiableAt ℝ Q₀ z →
    fderiv ℝ (fun p => fderiv ℝ j p v) z w =
    inner ℝ ((fderiv ℝ Q z) w-(fderiv ℝ Q₀ z) w) v.1 +
    (inner ℝ (R z) (((fderiv ℝ (fderiv ℝ ψ) z) w) v) +
      inner ℝ ((fderiv ℝ ψ z) w+(r*g) • (fderiv ℝ Q z) w) ((fderiv ℝ ψ z) v)) -
    inner ℝ w.2 v.2 - LinearMap.trace ℝ E
      ((J.comp ((H w) v) - (((J.comp (K w)).comp J).comp (K v))).toLinearMap) := by
  intro μ ψ Q Q₀ R j J K H hψ hd hψ₂ hd₂ hQ hQ₀
  let tr := fun p : P => LinearMap.trace ℝ E (((Ring.inverse (D p)).comp ((fderiv ℝ D p) v)).toLinearMap)
  have he (p : P) : fderiv ℝ j p v = inner ℝ (Q p-Q₀ p) v.1 + inner ℝ (R p) ((fderiv ℝ ψ p) v) -
      inner ℝ p.2 v.2-tr p := by
    let U := ((D p).toLinearMap.equivOfDetNeZero (hD p).ne').toContinuousLinearEquiv
    let e : Opˣ := ⟨U,U.symm,by ext; simp,by ext; simp⟩
    have he' : (e:Op) = D p := rfl
    have hInv : Ring.inverse (D p) = (U.symm : Op) := by rw [←he',Ring.inverse_unit]; rfl
    simp only [tr,hInv]
    exact joint_log_direction hF hL hZ g hr hs θ D hD p _ (hψ p).hasFDerivAt _ (hd p).hasFDerivAt U rfl v
  have hR := (hψ z).hasFDerivAt.add (hQ.hasFDerivAt.const_smul (r*g))
  have h1 := (hQ.hasFDerivAt.sub hQ₀.hasFDerivAt).inner ℝ (hasFDerivAt_const (x:=z) v.1)
  have hev := hψ₂.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)
  have h2 := hR.inner ℝ hev
  have h3 := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.inner ℝ (hasFDerivAt_const (x:=z) v.2)
  have hJ := inverse_jet D (hd z) (hD z)
  have hdv := hd₂.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)
  have htr : DifferentiableAt ℝ tr z := by
    change DifferentiableAt ℝ ((trMap (E:=E)) ∘ (fun p => (Ring.inverse (D p)).comp ((fderiv ℝ D p) v))) z
    exact ((trMap (E:=E)).hasFDerivAt.comp z (hJ.clm_comp hdv)).differentiableAt
  have ht := congrArg (fun A : P→L[ℝ]ℝ => A w) (((h1.add h2).sub h3).sub htr.hasFDerivAt).fderiv
  rw [funext he]
  change fderiv ℝ (fun p => inner ℝ (Q p-Q₀ p) v.1 + inner ℝ (R p) ((fderiv ℝ ψ p) v) -
      inner ℝ p.2 v.2-tr p) z w = _ at ht
  rw [ht]
  have htrace := jacobi_trace_jet D (hd z) hd₂ (hD z) v w
  change fderiv ℝ tr z w = _ at htrace
  simp only [add_apply,sub_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply,zero_apply,inner_zero_right,zero_add,smul_apply,
    ContinuousLinearMap.flip_apply,htrace,map_zero]
  rfl
private local instance : NormedAddCommGroup (P→L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (P→L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
private local instance : NormedAddCommGroup (P→L[ℝ] E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (P→L[ℝ] E) := ContinuousLinearMap.toNormedSpace
/-- Operator bound for the second derivative in joint center/tape space.
All potentially large center terms cancel, leaving only the centered
observation-plus-force factor R, numerical chart jets, and bounded derivatives
of the two smoothed forces. -/
theorem native_joint_hessian_cap {F : E→ℝ} (hF : ContDiff ℝ 1 F)
    {L : ℝ≥0} (hL : LipschitzWith L (gradient F))
    (hZ : Integrable (fun u => exp (-F u)) (volume : Measure E))
    {r s : ℝ} (g : ℝ) (hr : 0<r) (hs : 0<s)
    (θ : E → E ≃ᵐ E) (z : P) :
    let μ := gibbs F
    let ψ := fun p : P => θ p.1 p.2
    let D := fun p : P => fderiv ℝ (fun a => θ p.1 a) p.2
    let Q := fun p : P => meanForce μ F (r*s) (shiftedCenter p.1 r g (ψ p))
    let Q₀ := fun p : P => meanForce μ F r p.1
    let R := ψ z+(r*g) • Q z
    let j := fun p : P => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 r g s y)
      (θ p.1) (fun a => D (p.1,a)) p.2
    let J := Ring.inverse (D z)
    let K := fderiv ℝ D z
    let H := fderiv ℝ (fderiv ℝ D) z
    let dψ := fderiv ℝ ψ z
    let d₂ψ := fderiv ℝ (fderiv ℝ ψ) z
    let dQ := fderiv ℝ Q z
    let dQ₀ := fderiv ℝ Q₀ z
    (∀ p, 0<(D p).det) → Differentiable ℝ ψ → Differentiable ℝ D →
    DifferentiableAt ℝ (fderiv ℝ ψ) z → DifferentiableAt ℝ (fderiv ℝ D) z →
    DifferentiableAt ℝ Q z → DifferentiableAt ℝ Q₀ z →
    ‖fderiv ℝ (fderiv ℝ j) z‖ ≤
      ‖dQ‖+‖dQ₀‖ + ‖R‖*‖d₂ψ‖ + (‖dψ‖+‖r*g‖*‖dQ‖)*‖dψ‖ + 1 +
      (Module.finrank ℝ E)*(‖J‖*‖H‖+‖J‖^2*‖K‖^2) := by
  intro μ ψ D Q Q₀ R j J K H dψ d₂ψ dQ dQ₀ hD hψ hd hψ₂ hd₂ hQ hQ₀
  by_cases hdiff : DifferentiableAt ℝ (fderiv ℝ j) z
  · apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro w
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    let C := (Module.finrank ℝ E:ℝ)*(‖J‖*‖H‖+‖J‖^2*‖K‖^2)
    have h1 : |inner ℝ (dQ w-dQ₀ w) v.1| ≤ (‖dQ‖+‖dQ₀‖)*‖w‖*‖v‖ := by
      have h := (norm_sub_le (dQ w) (dQ₀ w)).trans (add_le_add (dQ.le_opNorm w) (dQ₀.le_opNorm w))
      rw [←add_mul] at h
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h (norm_fst_le v) (norm_nonneg _) (by positivity))
    have h2 : |inner ℝ R ((d₂ψ w) v)| ≤ (‖R‖*‖d₂ψ‖)*‖w‖*‖v‖ := by
      have h := ((d₂ψ w).le_opNorm v).trans (mul_le_mul_of_nonneg_right (d₂ψ.le_opNorm w) (norm_nonneg _))
      exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans_eq (by ring)
    have h3 : |inner ℝ (dψ w+(r*g) • dQ w) (dψ v)| ≤ (‖dψ‖+‖r*g‖*‖dQ‖)*‖dψ‖*‖w‖*‖v‖ := by
      have h := norm_add_le (dψ w) ((r*g) • dQ w)
      rw [norm_smul] at h
      have ht := h.trans (add_le_add (dψ.le_opNorm w) (mul_le_mul_of_nonneg_left (dQ.le_opNorm w) (norm_nonneg _)))
      exact ((abs_real_inner_le_norm _ _).trans (mul_le_mul ht (dψ.le_opNorm v) (norm_nonneg _) (by positivity))).trans_eq (by ring)
    have h4 : |inner ℝ w.2 v.2| ≤ ‖w‖*‖v‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le w) (norm_snd_le v) (norm_nonneg _) (norm_nonneg _))
    have h5 := jacobi_trace_second_bound J K H v w
    have htrue := joint_log_second_direction hF hL hZ g hr hs θ D hD z v w hψ hd hψ₂ hd₂ hQ hQ₀
    have hv := congrArg (fun A : P→L[ℝ]ℝ => A w) (hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (x:=z) v)).fderiv
    simp only [add_apply,ContinuousLinearMap.comp_apply,zero_apply,map_zero,zero_add,ContinuousLinearMap.flip_apply] at hv
    change fderiv ℝ (fun p => fderiv ℝ j p v) z w = _ at hv
    rw [Real.norm_eq_abs,←hv,htrue]
    change |inner ℝ (dQ w-dQ₀ w) v.1 +
        (inner ℝ R ((d₂ψ w) v)+inner ℝ (dψ w+(r*g) • dQ w) (dψ v)) -
        inner ℝ w.2 v.2 - LinearMap.trace ℝ E _| ≤ _
    exact ((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add le_rfl (abs_add_le _ _))) le_rfl)) le_rfl)).trans
      ((add_le_add (add_le_add (add_le_add h1 (add_le_add h2 h3)) h4) h5).trans_eq (by ring))
  · rw [fderiv_zero_of_not_differentiableAt hdiff,ContinuousLinearMap.opNorm_zero]
    positivity
omit [MeasurableSpace E] [BorelSpace E] in
private theorem det_C2 : ContDiff ℝ 2 (fun A : E→L[ℝ] E => A.det) := by
  classical
  let b := Module.finBasis ℝ E
  have hd (A : E→L[ℝ] E) : A.det = (LinearMap.toMatrix b b A.toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hd, Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  let f := fun i (A : E→L[ℝ] E) => LinearMap.toMatrix b b A.toLinearMap (σ i) i
  have hf (i : Fin (Module.finrank ℝ E)) : ContDiff ℝ 2 (f i) := by
    let L := (b.coord (σ i)).toContinuousLinearMap.comp (ContinuousLinearMap.apply ℝ E (b i))
    have he : (L : (E→L[ℝ] E)→ℝ) = f i := by
      funext A
      simp only [f,L,LinearMap.toMatrix_apply,← Module.Basis.coord_apply,ContinuousLinearMap.coe_coe,
        ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
      rfl
    exact he ▸ L.contDiff
  have h (s : Finset (Fin (Module.finrank ℝ E))) : ContDiff ℝ 2 (fun A => ∏ i ∈ s, f i A) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (contDiff_const : ContDiff ℝ 2 (fun _ : Op => (1:ℝ)))
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hf i).mul ih
  exact h Finset.univ
/-- Native log density is genuinely twice differentiable under C² joint
observation and tape-Jacobian jets. In particular the Hessian bound is not
using Lean's zero default for nonexistent derivatives. -/
theorem native_joint_log_C2 (μ : Measure E) [IsProbabilityMeasure μ]
    {r s : ℝ} (g : ℝ) (hr : 0<r) (hs : 0<s) (θ : E → E ≃ᵐ E) :
    let ψ := fun p : P => θ p.1 p.2
    let D := fun p : P => fderiv ℝ (fun a => θ p.1 a) p.2
    let j := fun p : P => chartLog gaussianPDF' (fun y => gaussianPDF' y*forceWeight μ p.1 r g s y)
      (θ p.1) (fun a => D (p.1,a)) p.2
    (∀ p, 0<(D p).det) → ContDiff ℝ 2 ψ → ContDiff ℝ 2 D → ContDiff ℝ 2 j := by
  intro ψ D j hD hψ hd
  let W := smoothedPotential μ (r*s)
  let W₀ := smoothedPotential μ r
  have he : j = fun p : P => (1/2:ℝ)*(‖ψ p‖^2-‖p.2‖^2)+W (shiftedCenter p.1 r g (ψ p))-
    W₀ p.1-log (D p).det :=
    funext (fun p => chartLog_eq_energy μ p.1 g hr hs (θ p.1) _ (fun a => hD (p.1,a)) p.2)
  rw [he]
  have hw := smoothedPotential_contDiff μ (mul_pos hr hs)
  have hw₀ := smoothedPotential_contDiff μ hr
  have hc : ContDiff ℝ 2 (fun p : P => shiftedCenter p.1 r g (ψ p)) :=
    contDiff_fst.add (contDiff_const.smul hψ)
  have hlog : ContDiff ℝ 2 (fun p => log (D p).det) :=
    (det_C2.comp hd).log (fun p => (hD p).ne')
  have hn : ContDiff ℝ 2 (fun p : P => ‖ψ p‖^2) := hψ.norm_sq (𝕜:=ℝ)
  have hn' : ContDiff ℝ 2 (fun p : P => ‖p.2‖^2) := (contDiff_snd : ContDiff ℝ 2 (Prod.snd : P→E)).norm_sq (𝕜:=ℝ)
  exact (((contDiff_const.mul (hn.sub hn')).add (hw.comp hc)).sub (hw₀.comp contDiff_fst)).sub hlog
open private gradient_lipschitz_of_bounds from ColdStartV13.GainFieldLipschitz
/-- Original normalized C¹ target discharges all force-derivative inputs to
the joint score Hessian bound. In particular the price of differentiating
the fresh observed force is b(1+|rg|‖dψ‖), with no dependence on center. -/
theorem v13_fresh_force_jets {U : E → ℝ} {κ b r s g : ℝ}
    (hk : 1 ≤ κ) (hb : 0 < b) (hr : 0 < r) (hr1 : r ≤ 1) (hs : 0 < s) (hvar : s^2+g^2=1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn Set.univ κ⁻¹ U)
    (hLip : ∀ x y, ‖fderiv ℝ U x-fderiv ℝ U y‖ ≤ ‖x-y‖)
    (x₀ : E) (hmode : ∀ x, U x₀ ≤ U x) (ψ : P→E) (z : P) (hψ : DifferentiableAt ℝ ψ z) :
    let F := scaledPotential U b
    let μ := gibbs F
    let Q := fun p : P => meanForce μ F (r*s) (shiftedCenter p.1 r g (ψ p))
    let Q₀ := fun p : P => meanForce μ F r p.1
    DifferentiableAt ℝ Q z ∧ DifferentiableAt ℝ Q₀ z ∧
      ‖fderiv ℝ Q z‖ ≤ b*(1+‖r*g‖*‖fderiv ℝ ψ z‖) ∧ ‖fderiv ℝ Q₀ z‖ ≤ b := by
  intro F μ Q Q₀
  have hk' := zero_lt_one.trans_le hk
  have hF : ContDiff ℝ 1 F := hU.comp (contDiff_const.smul contDiff_id)
  have hFL := GainFieldLipschitz.lipschitz_scaled_gradient (hU.differentiable one_ne_zero) hLip (⟨b,hb.le⟩:ℝ≥0)
  have hZ := scaled_integrable hb (gibbs_integrable_of_mode (inv_pos.mpr hk') hsc hU.continuous x₀ hmode)
  let : IsProbabilityMeasure μ := gibbs_probability hZ
  have hs1 : s ≤ 1 := by nlinarith only [sq_nonneg g,hvar,hs]
  have ht1 : r*s ≤ 1 := (mul_le_mul hr1 hs1 hs.le zero_le_one).trans_eq (by norm_num)
  have hforce (t : ℝ) (ht : 0<t) (ht' : t ≤ 1) :
      Differentiable ℝ (meanForce μ F t) ∧ LipschitzWith (⟨b,hb.le⟩:ℝ≥0) (meanForce μ F t) := by
    have c := SmoothGibbsCurvature.v13_normalized_posterior_curvature hk hb ht ht' hsc
      (hU.differentiable one_ne_zero) hLip x₀ hmode
    have W := smoothedPotential_contDiff μ ht
    have he : meanForce μ F t = gradient (smoothedPotential μ t) :=
      funext (fun _ => meanForce_eq_gradient_smoothed hF hFL hZ ht _)
    rw [he]
    refine ⟨?_,gradient_lipschitz_of_bounds W (show 0≤b/(κ+b) by positivity) hb.le c.2.1⟩
    exact (toDual ℝ E).symm.toContinuousLinearEquiv.differentiable.comp
      (W.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiable_one
  let X := ContinuousLinearMap.fst ℝ E E
  let c := fun p : P => shiftedCenter p.1 r g (ψ p)
  have hc : HasFDerivAt c (X+(r*g) • fderiv ℝ ψ z) z := X.hasFDerivAt.add (hψ.hasFDerivAt.const_smul _)
  obtain ⟨h₁,H₁⟩ := hforce (r*s) (mul_pos hr hs) ht1
  obtain ⟨h₂,H₂⟩ := hforce r hr hr1
  have hq := (h₁ (c z)).hasFDerivAt.comp z hc
  have hq₀ := (h₂ z.1).hasFDerivAt.comp z (X.hasFDerivAt (x:=z))
  refine ⟨hq.differentiableAt,hq₀.differentiableAt,?_,?_⟩
  · change ‖fderiv ℝ (meanForce μ F (r*s) ∘ c) z‖ ≤ _
    rw [hq.fderiv]
    have hcx : ‖X+(r*g) • fderiv ℝ ψ z‖ ≤ 1+‖r*g‖*‖fderiv ℝ ψ z‖ := by
      exact (norm_add_le X ((r*g) • fderiv ℝ ψ z)).trans
        (add_le_add (ContinuousLinearMap.norm_fst_le ℝ E E) (ContinuousLinearMap.opNorm_smul_le _ _))
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ H₁) hcx (norm_nonneg _) hb.le)
  · change ‖fderiv ℝ (meanForce μ F r ∘ Prod.fst) z‖ ≤ _
    rw [hq₀.fderiv]
    exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
      (norm_fderiv_le_of_lipschitz ℝ H₂) (ContinuousLinearMap.norm_fst_le ℝ E E)
        (norm_nonneg _) hb.le)).trans_eq (mul_one _)
#print axioms chartLog_eq_energy
#print axioms trace_bound
#print axioms joint_log_direction
#print axioms joint_log_gradient_cap
#print axioms native_joint_gradient_cap
#print axioms jacobi_trace_jet
#print axioms jacobi_trace_second_bound
#print axioms joint_log_second_direction
#print axioms native_joint_hessian_cap
#print axioms native_joint_log_C2
#print axioms v13_fresh_force_jets
end
end ColdStartV13.VisitFreshJointScore
