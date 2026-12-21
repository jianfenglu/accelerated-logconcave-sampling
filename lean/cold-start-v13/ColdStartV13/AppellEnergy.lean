import ColdStartV13.GibbsPoincareLowerOnly
import ColdStartV13.GaussianSobolev

/-!
# Hilbert–Schmidt Poincaré iteration in v13 Appendix A

An ordered derivative tensor has a square-energy obtained by summing
over all words of coordinate indices of a fixed length. Iterated
Poincaré is applied to each genuine derivative field with mean zero,
without a dimension factor. This isolates the Appell argument's
analytic step independently of identifying the Appell polynomials or
of the subsequent logarithmic cumulant majorization.
-/

namespace ColdStartV13.AppellEnergy

open MeasureTheory ProbabilityTheory Set Finset InnerProductSpace
open ColdStartV13.GaussianSobolev
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Scalar Poincaré in standard orthonormal coordinates. -/
def CoordinatePoincare (p : Measure (V ι)) (c : ℝ) : Prop :=
  ∀ f : V ι → ℝ, ContDiff ℝ 1 f → MemLp f 2 p →
    (∀ i, MemLp (partialD i f) 2 p) →
    variance f p ≤ c * (∑ i, ∫ z, (partialD i f z)^2 ∂p)

private theorem gradient_coordinate (f : V ι → ℝ) (z : V ι) (i : ι) :
    partialD i f z = gradient f z i := by
  rw [partialD, ← inner_gradient_left]
  rw [basisDir, EuclideanSpace.inner_single_right]
  simp

theorem gradient_sq_norm_eq_partial_energy (f : V ι → ℝ) (z : V ι) :
    ‖gradient f z‖^2 = ∑ i, (partialD i f z)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [gradient_coordinate]

omit [DecidableEq ι] in
private theorem gradient_continuous {f : V ι → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (toDual ℝ (V ι)).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- The manuscript's Gibbs Poincaré estimate, put directly in
Hilbert–Schmidt coordinates without strengthening its test domain. -/
theorem gibbs_coordinate_poincare {W : V ι → ℝ} {m : ℝ} (hm : 0 < m)
    (hW : Continuous W) (hcv : StrongConvexOn (univ : Set (V ι)) m W)
    (z₀ : V ι) (hmode : ∀ z, W z₀ ≤ W z) :
    CoordinatePoincare (GibbsCurvature.gibbs W) m⁻¹ := by
  intro f hcf hF hDf
  let p := GibbsCurvature.gibbs W
  have hi (i : ι) : Integrable (fun z => (partialD i f z)^2) p :=
    (hDf i).integrable_sq
  have hg : MemLp (gradient f) 2 p := by
    apply (memLp_two_iff_integrable_sq_norm (gradient_continuous hcf).aestronglyMeasurable).mpr
    simp_rw [gradient_sq_norm_eq_partial_energy]
    exact integrable_finsetSum _ (fun i _ => hi i)
  have hp := GibbsPoincareLowerOnly.gibbs_poincare_of_strongConvex hm hW hcv z₀ hmode hcf hF hg
  simp_rw [gradient_sq_norm_eq_partial_energy] at hp
  rw [integral_finsetSum Finset.univ (fun i _ => hi i)] at hp
  exact hp

/-- The innermost derivative is applied first. This order agrees
with feeding the first coordinate into the growing tensor of
Fréchet derivatives; repeated coordinates are allowed. -/
def mixedPartial : (n : ℕ) → (Fin n → ι) → (V ι → ℝ) → (V ι → ℝ)
  | 0, _, f => f
  | n+1, ix, f => mixedPartial n (Fin.tail ix) (partialD (ix 0) f)

theorem mixedPartial_cons (n : ℕ) (i : ι) (ix : Fin n → ι) (f : V ι → ℝ) :
    mixedPartial (n+1) (Fin.cons i ix) f = mixedPartial n ix (partialD i f) := by
  simp [mixedPartial]

/-- Exact Hilbert–Schmidt energy (the L² integral of the sum of squares
when all components are L²). No count of coordinates is pulled out. -/
def mixedEnergy (p : Measure (V ι)) (n : ℕ) (f : V ι → ℝ) : ℝ :=
  ∑ ix : Fin n → ι, ∫ z, (mixedPartial n ix f z)^2 ∂p

theorem mixedEnergy_zero (p : Measure (V ι)) (f : V ι → ℝ) :
    mixedEnergy p 0 f = ∫ z, (f z)^2 ∂p := by
  classical
  let ix : Fin 0 → ι := Fin.elim0
  unfold mixedEnergy
  simp only [mixedPartial]
  exact Finset.sum_eq_single ix (fun y _ h => (h (Subsingleton.elim _ _)).elim)
    (fun h => (h (Finset.mem_univ _)).elim)

theorem mixedEnergy_succ (p : Measure (V ι)) (n : ℕ) (f : V ι → ℝ) :
    mixedEnergy p (n+1) f = ∑ i, mixedEnergy p n (partialD i f) := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => ι)
  unfold mixedEnergy
  calc
    _ = ∑ it : ι × (Fin n → ι), ∫ z, (mixedPartial (n+1) (e it) f z)^2 ∂p := by
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, mixedPartial_cons]

theorem mixedEnergy_eq_integral_finset_sum (p : Measure (V ι))
    (n : ℕ) (f : V ι → ℝ)
    (hf : ∀ ix, MemLp (mixedPartial n ix f) 2 p) :
    mixedEnergy p n f = ∫ z, ∑ ix : Fin n → ι, (mixedPartial n ix f z)^2 ∂p := by
  unfold mixedEnergy
  rw [integral_finsetSum Finset.univ (fun ix _ => (hf ix).integrable_sq)]

private theorem mixedEnergy_one (p : Measure (V ι)) (f : V ι → ℝ) :
    mixedEnergy p 1 f = ∑ i, ∫ z, (partialD i f z)^2 ∂p := by
  simp only [mixedEnergy_succ, mixedEnergy_zero]

/-- Exact higher order Poincaré iteration from centered lower
derivatives. The conclusion sums all mixed derivative tuples and
has no enumeration-dependent constant. This is the analytic step of
the Appell polynomial estimate, not an assumption of it. -/
theorem centered_mixedEnergy_le (p : Measure (V ι)) [IsProbabilityMeasure p]
    {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare p c)
    (n : ℕ) (f : V ι → ℝ)
    (hC : ∀ k < n, ∀ ix, ContDiff ℝ 1 (mixedPartial k ix f))
    (hI : ∀ k ≤ n, ∀ ix, MemLp (mixedPartial k ix f) 2 p)
    (hZ : ∀ k < n, ∀ ix, (∫ z, mixedPartial k ix f z ∂p) = 0) :
    (∫ z, (f z)^2 ∂p) ≤ c^n * mixedEnergy p n f := by
  induction n generalizing f with
  | zero => simp only [pow_zero, one_mul, mixedEnergy_zero, le_refl]
  | succ n ih =>
    let e : Fin 0 → ι := Fin.elim0
    have hfC : ContDiff ℝ 1 f := hC 0 (by omega) e
    have hfI : MemLp f 2 p := hI 0 (by omega) e
    have hfZ : (∫ z, f z ∂p) = 0 := hZ 0 (by omega) e
    have hdI (i : ι) : MemLp (partialD i f) 2 p := by
      have h := hI 1 (by omega) (Fin.cons i e)
      rw [mixedPartial_cons] at h
      exact h
    have hstep : (∫ z, (f z)^2 ∂p) ≤ c*(∑ i, ∫ z, (partialD i f z)^2 ∂p) := by
      have h := hp f hfC hfI hdI
      rwa [variance_eq_sub hfI, hfZ, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at h
    have hnext (i : ι) : (∫ z, (partialD i f z)^2 ∂p) ≤ c^n*mixedEnergy p n (partialD i f) := by
      apply ih
      · intro k hk ix
        simpa only [mixedPartial_cons] using hC (k+1) (by omega) (Fin.cons i ix)
      · intro k hk ix
        simpa only [mixedPartial_cons] using hI (k+1) (by omega) (Fin.cons i ix)
      · intro k hk ix
        simpa only [mixedPartial_cons] using hZ (k+1) (by omega) (Fin.cons i ix)
    refine hstep.trans ?_
    rw [mixedEnergy_succ, pow_succ', mul_assoc, mul_sum (a := c^n)]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hnext i) hc

/-- If the highest mixed derivative equals a deterministic tensor,
the right side is exactly its Hilbert–Schmidt square, with the
expected Poincaré scale raised to the order. -/
theorem centered_tensor_energy_bound (p : Measure (V ι)) [IsProbabilityMeasure p]
    {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare p c)
    (n : ℕ) (f : V ι → ℝ) (T : (Fin n → ι) → ℝ)
    (hC : ∀ k < n, ∀ ix, ContDiff ℝ 1 (mixedPartial k ix f))
    (hI : ∀ k ≤ n, ∀ ix, MemLp (mixedPartial k ix f) 2 p)
    (hZ : ∀ k < n, ∀ ix, (∫ z, mixedPartial k ix f z ∂p) = 0)
    (hT : ∀ ix z, mixedPartial n ix f z = T ix) :
    (∫ z, (f z)^2 ∂p) ≤ c^n * ∑ ix, (T ix)^2 := by
  have h := centered_mixedEnergy_le p hc hp n f hC hI hZ
  unfold mixedEnergy at h
  simpa only [hT, integral_const, probReal_univ, one_smul] using h

/-- The exact normalized top tensor obtained by symmetrizing the
ordered coordinate coefficients of a homogeneous polynomial. -/
def symTensor (n : ℕ) (T : (Fin n → ι) → ℝ) (ix : Fin n → ι) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), T (ix ∘ σ)) / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

omit [Fintype ι] [DecidableEq ι] in
private theorem positive_card_perm (n : ℕ) : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin n)))

omit [DecidableEq ι] in
/-- Symmetrization costs at most one in the full Hilbert–Schmidt norm;
this holds also when tensor entries repeat coordinate indices. -/
theorem symTensor_energy_le (n : ℕ) (T : (Fin n → ι) → ℝ) :
    (∑ ix, (symTensor n T ix)^2) ≤ ∑ ix, (T ix)^2 := by
  classical
  let q : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hq : 0 < q := positive_card_perm n
  have hp (ix : Fin n → ι) :
      (symTensor n T ix)^2 ≤ (∑ σ : Equiv.Perm (Fin n), T (ix ∘ σ)^2)/q := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
      (fun _ => (1 : ℝ)) (fun σ => T (ix ∘ σ))
    simp only [one_mul, mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at h
    change (∑ σ : Equiv.Perm (Fin n), T (ix ∘ σ))^2 ≤
      q * ∑ σ : Equiv.Perm (Fin n), T (ix ∘ σ)^2 at h
    unfold symTensor
    change ((∑ σ : Equiv.Perm (Fin n), T (ix ∘ σ))/q)^2 ≤ _
    rw [div_pow]
    calc
      _ ≤ (q*(∑ σ : Equiv.Perm (Fin n), T (ix ∘ σ)^2))/q^2 :=
          div_le_div_of_nonneg_right h (sq_nonneg _)
      _ = _ := by field_simp
  refine (sum_le_sum fun ix _ => hp ix).trans_eq ?_
  rw [← sum_div, sum_comm]
  have hperm (σ : Equiv.Perm (Fin n)) :
      (∑ ix, T (ix ∘ σ)^2) = ∑ ix, (T ix)^2 := by
    let e : (Fin n → ι) ≃ (Fin n → ι) := Equiv.arrowCongr σ.symm (Equiv.refl ι)
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  simp only [hperm,sum_const,card_univ,nsmul_eq_mul]
  change (q*(∑ ix, (T ix)^2))/q = _
  exact mul_div_cancel_left₀ _ hq.ne'

/-- The transparent Appell estimate once one identifies the top
polynomial derivative with the symmetrized coefficient tensor and
the lower derivatives have zero expectation. No abstract tensor bound
is required; both the full mixed derivative sum and symmetrization are
verified above. -/
theorem centered_symTensor_energy_bound (p : Measure (V ι)) [IsProbabilityMeasure p]
    {c : ℝ} (hc : 0 ≤ c) (hp : CoordinatePoincare p c)
    (n : ℕ) (f : V ι → ℝ) (T : (Fin n → ι) → ℝ)
    (hC : ∀ k < n, ∀ ix, ContDiff ℝ 1 (mixedPartial k ix f))
    (hI : ∀ k ≤ n, ∀ ix, MemLp (mixedPartial k ix f) 2 p)
    (hZ : ∀ k < n, ∀ ix, (∫ z, mixedPartial k ix f z ∂p) = 0)
    (hT : ∀ ix z, mixedPartial n ix f z = symTensor n T ix) :
    (∫ z, (f z)^2 ∂p) ≤ c^n * ∑ ix, (T ix)^2 := by
  refine (centered_tensor_energy_bound p hc hp n f _ hC hI hZ hT).trans ?_
  exact mul_le_mul_of_nonneg_left (symTensor_energy_le n T) (pow_nonneg hc _)

/-- The analytic/normalization conditions that must be checked for an
Appell contraction. These fields do not assume a moment or operator
norm bound, nor identify the exponential generating function. -/
structure CenteredTopJet (p : Measure (V ι)) (n : ℕ)
    (f : V ι → ℝ) (T : (Fin n → ι) → ℝ) : Prop where
  smooth : ∀ k < n, ∀ ix, ContDiff ℝ 1 (mixedPartial k ix f)
  memLp : ∀ k ≤ n, ∀ ix, MemLp (mixedPartial k ix f) 2 p
  mean_zero : ∀ k < n, ∀ ix, (∫ z, mixedPartial k ix f z ∂p) = 0
  top_sym : ∀ ix z, mixedPartial n ix f z = symTensor n T ix

omit [DecidableEq ι] in
private theorem abs_integral_mul_le_energy (p : Measure (V ι)) {f g : V ι → ℝ}
    (hf : MemLp f 2 p) (hg : MemLp g 2 p) :
    |∫ z, f z*g z ∂p| ≤
      Real.sqrt (∫ z, (f z)^2 ∂p) * Real.sqrt (∫ z, (g z)^2 ∂p) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have ht : ENNReal.ofReal 2 = 2 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 2) p := by simpa only [ht] using hf
  have hg' : MemLp g (ENNReal.ofReal 2) p := by simpa only [ht] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow] at h
  refine le_trans ?_ h
  simpa only [Real.norm_eq_abs, abs_mul] using
    (norm_integral_le_integral_norm (μ := p) (f := fun z => f z*g z))

/-- For two such normalized contractions under unit Poincaré, the
bilinear mixed moment has operator norm at most one across the
two groups of slots, using the full Hilbert–Schmidt norm on each. -/
theorem paired_moment_bound (p : Measure (V ι)) [IsProbabilityMeasure p]
    (hp : CoordinatePoincare p 1) (m n : ℕ)
    (f g : V ι → ℝ) (T : (Fin m → ι) → ℝ) (S : (Fin n → ι) → ℝ)
    (hf : CenteredTopJet p m f T) (hg : CenteredTopJet p n g S) :
    |∫ z, f z*g z ∂p| ≤ Real.sqrt (∑ ix, (T ix)^2)*Real.sqrt (∑ ix, (S ix)^2) := by
  let ix : Fin 0 → ι := Fin.elim0
  have hfi : MemLp f 2 p := hf.memLp 0 (by omega) ix
  have hgi : MemLp g 2 p := hg.memLp 0 (by omega) ix
  have hF := centered_symTensor_energy_bound p zero_le_one hp m f T hf.smooth hf.memLp hf.mean_zero hf.top_sym
  have hG := centered_symTensor_energy_bound p zero_le_one hp n g S hg.smooth hg.memLp hg.mean_zero hg.top_sym
  simp only [one_pow, one_mul] at hF hG
  exact (abs_integral_mul_le_energy p hfi hgi).trans
    (mul_le_mul (Real.sqrt_le_sqrt hF) (Real.sqrt_le_sqrt hG) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end

end ColdStartV13.AppellEnergy
