import ColdStartV13.GaussianSobolev

/-!
# Gaussian divergence energy without compact support

This discharges the boundary-at-infinity issue in Appendix A on
polynomially growing C² fields. It uses integrable Gaussian
integration by parts directly (rather than a cutoff approximation).
The quantitative envelopes for the actual force and its derived
tensor fields are a separate input.
-/

namespace ColdStartV13.GaussianSobolevGrowth

open MeasureTheory ProbabilityTheory Filter Finset Set InnerProductSpace
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianGibbsIBP
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A global polynomial envelope, not requiring a uniform choice of its
constant or degree over a family. -/
def PolyGrowth (f : V ι → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z, |f z| ≤ C*(1+‖z‖^2)^k

theorem growth_const (c : ℝ) : PolyGrowth (fun _ : V ι => c) :=
  ⟨|c|, abs_nonneg _, 0, fun _ => by simp⟩

theorem PolyGrowth.mul {f g : V ι → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun z => f z*g z) := by
  obtain ⟨C,hC,m,hm⟩ := hf
  obtain ⟨D,hD,n,hn⟩ := hg
  refine ⟨C*D, mul_nonneg hC hD, m+n, fun z => ?_⟩
  rw [abs_mul, pow_add]
  calc
    _ ≤ (C*(1+‖z‖^2)^m)*(D*(1+‖z‖^2)^n) :=
      mul_le_mul (hm z) (hn z) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem PolyGrowth.add {f g : V ι → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun z => f z+g z) := by
  obtain ⟨C,hC,m,hm⟩ := hf
  obtain ⟨D,hD,n,hn⟩ := hg
  refine ⟨C+D, add_nonneg hC hD, max m n, fun z => ?_⟩
  have hz : 1 ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg ‖z‖]
  calc
    _ ≤ |f z|+|g z| := abs_add_le _ _
    _ ≤ C*(1+‖z‖^2)^m+D*(1+‖z‖^2)^n := add_le_add (hm z) (hn z)
    _ ≤ C*(1+‖z‖^2)^(max m n)+D*(1+‖z‖^2)^(max m n) :=
      add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (le_max_right _ _)) hD)
    _ = _ := by ring

theorem PolyGrowth.neg {f : V ι → ℝ} (hf : PolyGrowth f) : PolyGrowth (fun z => -f z) := by
  obtain ⟨C,hC,m,hm⟩ := hf
  exact ⟨C,hC,m,fun z => by simpa only [abs_neg] using hm z⟩

theorem PolyGrowth.sub {f g : V ι → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun z => f z-g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem growth_coord (i : ι) : PolyGrowth (fun z : V ι => z i) := by
  refine ⟨1, zero_le_one, 1, fun z => ?_⟩
  have h : |z i| ≤ ‖z‖ := by
    apply (abs_le).2 (abs_le_of_sq_le_sq' ?_ (norm_nonneg _))
    rw [EuclideanSpace.real_norm_sq_eq]
    exact single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  simp only [one_mul,pow_one]
  exact h.trans (by nlinarith [sq_nonneg (‖z‖-1)])

private theorem integral_gauss_pow (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : V ι => Real.exp (-b*‖z‖^2)) (volume : Measure (V ι)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : V ι)
  have hre := Complex.reCLM.integrable_comp hi
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
    zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.exp_ofReal_re] using hre

private theorem partition_integrable :
    Integrable (fun z : V ι => Real.exp (-potential z)) (volume : Measure (V ι)) := by
  convert integral_gauss_pow (ι := ι) (1/2) (by norm_num) using 2
  unfold potential
  ring

/-- Gaussian damping integrates every measurable real function with a
polynomial envelope under the actual Gaussian measure. -/
theorem PolyGrowth.integrable {f : V ι → ℝ} (hf : PolyGrowth f) (hfm : Measurable f) :
    Integrable f (gaussian ι) := by
  obtain ⟨C,hC,k,hk⟩ := hf
  let A : ℝ := C * 4^k * (k.factorial : ℝ) * Real.exp (1/4)
  unfold gaussian gibbs
  refine (integrable_tilted_iff (partition_integrable (ι := ι)) _).mpr ?_
  have hi := (integral_gauss_pow (ι := ι) (1/4) (by norm_num)).const_mul A
  have hm : Measurable (fun z : V ι => Real.exp (-potential z)*f z) := by
    unfold potential
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  let a := ‖z‖^2
  have ha : 0 ≤ a := sq_nonneg _
  have hexp := Real.pow_div_factorial_le_exp ((1+a)/4) (by positivity) k
  have hfac : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hpower : (1+a)^k ≤ 4^k*(k.factorial : ℝ)*Real.exp ((1+a)/4) := by
    have h := mul_le_mul_of_nonneg_left ((div_le_iff₀ hfac).mp hexp)
      (by positivity : 0 ≤ (4 : ℝ)^k)
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (by positivity : (4 : ℝ)^k ≠ 0)] at h
    simpa only [mul_assoc,mul_comm (Real.exp _) (k.factorial : ℝ)] using h
  simp only [smul_eq_mul]
  change ‖Real.exp (-((1/2)*a))*f z‖ ≤ A*Real.exp (-(1/4)*a)
  simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  calc
    _ ≤ Real.exp (-((1/2)*a))*(C*(1+a)^k) :=
      mul_le_mul_of_nonneg_left (hk z) (Real.exp_nonneg _)
    _ ≤ Real.exp (-((1/2)*a))*(C*(4^k*(k.factorial : ℝ)*Real.exp ((1+a)/4))) := by
      gcongr
    _ = _ := by
      have h : Real.exp (-((1/2)*a))*Real.exp ((1+a)/4) =
          Real.exp (1/4)*Real.exp (-(1/4)*a) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      dsimp only [A]
      linear_combination (C*4^k*(k.factorial : ℝ))*h

theorem PolyGrowth.memLp_two {f : V ι → ℝ} (hf : PolyGrowth f) (hm : Measurable f) :
    MemLp f 2 (gaussian ι) := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simpa only [pow_two] using (hf.mul hf).integrable (hm.mul hm)


variable [DecidableEq ι]

private theorem potential_partial (z : V ι) (i : ι) :
    fderiv ℝ potential z (basisDir i) = z i := by
  unfold potential
  rw [fderiv_const_mul (hasStrictFDerivAt_norm_sq z).differentiableAt, fderiv_norm_sq_apply]
  simp [smul_apply, two_smul, innerSL_apply_apply, basisDir, EuclideanSpace.inner_single_right]
  ring

private theorem partial_contDiff {k : ℕ} {f : V ι → ℝ}
    (hf : ContDiff ℝ (k+1 : ℕ) f) (i : ι) :
    ContDiff ℝ k (partialD i f) :=
  (hf.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const

private theorem adjoint_contDiff {k : ℕ} {f : V ι → ℝ}
    (hf : ContDiff ℝ (k+1 : ℕ) f) (i : ι) :
    ContDiff ℝ k (adjoint i f) :=
  ((EuclideanSpace.proj i).contDiff.mul (hf.of_le (by norm_cast;omega))).sub
    (partial_contDiff hf i)

private theorem partial_mul {f g : V ι → ℝ} {z : V ι}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : ι) :
    partialD i (fun x => f x*g x) z = partialD i f z*g z + f z*partialD i g z := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold partialD
  change fderiv ℝ (f*g) z (basisDir i) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem adjoint_growth {i : ι} {f : V ι → ℝ} (hf : PolyGrowth f)
    (hfi : PolyGrowth (partialD i f)) : PolyGrowth (adjoint i f) :=
  ((growth_coord i).mul hf).sub hfi

private theorem adjoint_pair (i : ι) {f g : V ι → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hp : PolyGrowth f) (hq : PolyGrowth g)
    (hpi : PolyGrowth (partialD i f)) (hqi : PolyGrowth (partialD i g)) :
    (∫ z, adjoint i f z*g z ∂gaussian ι) =
      ∫ z, f z*partialD i g z ∂gaussian ι := by
  let W : V ι → ℝ := potential
  let p := gaussian ι
  let u : V ι → ℝ := fun z => f z*g z
  have hu : ContDiff ℝ 1 u := hf.mul hg
  have hW1 : ContDiff ℝ 1 W := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hW : Differentiable ℝ W := hW1.differentiable one_ne_zero
  have hiW : MemLp (fun z => fderiv ℝ W z (basisDir i)) 2 p := by
    simpa only [W,potential_partial] using (growth_coord i).memLp_two (EuclideanSpace.proj i).continuous.measurable
  have hU (z : V ι) : partialD i u z = partialD i f z*g z+f z*partialD i g z :=
    partial_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z) i
  have hUd : Integrable (partialD i u) p := by
    apply PolyGrowth.integrable _ (partial_contDiff (k := 0) hu i).continuous.measurable
    have hh : partialD i u = (fun z => partialD i f z*g z+f z*partialD i g z) := funext hU
    rw [hh]
    exact (hpi.mul hq).add (hp.mul hqi)
  have hU2 : MemLp u 2 p := (hp.mul hq).memLp_two hu.continuous.measurable
  have h := integral_fderiv_eq_integral_score_mul W u (basisDir i) hW
    (hu.differentiable one_ne_zero) partition_integrable hiW hU2 hUd
  change (∫ z, partialD i u z ∂p) = ∫ z, fderiv ℝ W z (basisDir i)*u z ∂p at h
  simp_rw [hU,W,potential_partial,u] at h
  have h1 : Integrable (fun z => partialD i f z*g z) p :=
    (hpi.mul hq).integrable ((partial_contDiff (k := 0) hf i).continuous.mul hg.continuous).measurable
  have h2 : Integrable (fun z => f z*partialD i g z) p :=
    (hp.mul hqi).integrable (hf.continuous.mul (partial_contDiff (k := 0) hg i).continuous).measurable
  have h3 : Integrable (fun z => z i*(f z*g z)) p :=
    ((growth_coord i).mul (hp.mul hq)).integrable ((EuclideanSpace.proj i).continuous.mul hu.continuous).measurable
  rw [integral_add h1 h2] at h
  change (∫ z, adjoint i f z*g z ∂p) = _
  simp_rw [adjoint,sub_mul,mul_assoc]
  rw [integral_sub h3 h1]
  linarith

/-- C² polynomial-growth control through two Gaussian derivatives.
For extra center or tensor indices it can be imposed coordinatewise. -/
structure GrowthTwo (f : V ι → ℝ) : Prop where
  value : PolyGrowth f
  first : ∀ i, PolyGrowth (partialD i f)
  second : ∀ i j, PolyGrowth (partialD i (partialD j f))

private theorem adjoint_pair_cross (i j : ι) {f g : V ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfg : GrowthTwo f) (hgg : GrowthTwo g) :
    (∫ z, adjoint i f z*adjoint j g z ∂gaussian ι) =
      (∫ z, partialD j f z*partialD i g z ∂gaussian ι) +
        if j=i then (∫ z, f z*g z ∂gaussian ι) else 0 := by
  classical
  let p := gaussian ι
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hgi := partial_contDiff (k := 1) hg i
  have hAj : PolyGrowth (adjoint j g) := adjoint_growth hgg.value (hgg.first j)
  have hAji : PolyGrowth (partialD i (adjoint j g)) := by
    have hh : partialD i (adjoint j g) = fun z => adjoint j (partialD i g) z + if j=i then g z else 0 :=
      funext (partial_adjoint_comm hg i j)
    rw [hh]
    apply PolyGrowth.add (adjoint_growth (hgg.first i) (hgg.second j i))
    split
    · exact hgg.value
    · exact growth_const 0
  rw [adjoint_pair i hf1 (adjoint_contDiff (k := 1) hg j) hfg.value hAj (hfg.first i) hAji]
  simp_rw [partial_adjoint_comm hg, mul_add]
  have ha : Integrable (fun z => f z*adjoint j (partialD i g) z) p :=
    (hfg.value.mul (adjoint_growth (hgg.first i) (hgg.second j i))).integrable
      (hf.continuous.mul (adjoint_contDiff (k := 0) hgi j).continuous).measurable
  have hb : Integrable (fun z => f z*(if j=i then g z else 0)) p := by
    split
    · exact (hfg.value.mul hgg.value).integrable (hf.continuous.mul hg.continuous).measurable
    · simp
  rw [integral_add ha hb]
  have hcross := adjoint_pair j hgi hf1 (hgg.first i) hfg.value (hgg.second j i) (hfg.first j)
  simp_rw [mul_comm] at hcross
  have he : (∫ z, partialD i g z * partialD j f z ∂p) =
      ∫ z, partialD j f z * partialD i g z ∂p :=
    integral_congr_ae (ae_of_all _ (fun z => mul_comm _ _))
  rw [hcross,he]
  by_cases hj : j=i <;> simp [hj,p]

/-- The vector-field Gaussian Bochner identity on the normalized
quadratic density, for noncompact fields of polynomial growth. -/
theorem divergence_energy_eq (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUg : ∀ i, GrowthTwo (U i)) :
    (∫ z, (divergence U z)^2 ∂gaussian ι) =
      ∑ i, (∫ z, (U i z)^2 ∂gaussian ι) +
        ∑ i, ∑ j, (∫ z, partialD j (U i) z * partialD i (U j) z ∂gaussian ι) := by
  classical
  let p := gaussian ι
  let A := fun i : ι => adjoint i (U i)
  have hF (i j : ι) : Integrable (fun z => A i z*A j z) p := by
    have hC (k : ι) : Continuous (A k) := (adjoint_contDiff (k := 1) (hU k) k).continuous
    have hAg (i : ι) : PolyGrowth (A i) := adjoint_growth (hUg i).value ((hUg i).first i)
    exact ((hAg i).mul (hAg j)).integrable ((hC i).mul (hC j)).measurable
  have hI (i : ι) : Integrable (fun z => ∑ j, A i z*A j z) p :=
    integrable_finsetSum _ (fun j _ => hF i j)
  change (∫ z, (∑ i, A i z)^2 ∂p) = _
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
  have hSum (i : ι) : (∫ z, ∑ j, A i z*A j z ∂p) =
      ∑ j, ∫ z, A i z*A j z ∂p := integral_finsetSum Finset.univ (fun j _ => hF i j)
  simp_rw [hSum]
  have hCross (i j : ι) :
      (∫ z, A i z*A j z ∂p) = (∫ z, partialD j (U i) z*partialD i (U j) z ∂p) +
        if j=i then (∫ z, U i z*U j z ∂p) else 0 :=
    adjoint_pair_cross i j (hU i) (hU j) (hUg i) (hUg j)
  simp_rw [hCross, sum_add_distrib]
  have hdiag (i : ι) :
      (∑ j : ι, if j=i then ∫ z, U i z*U j z ∂p else 0) = ∫ z, U i z*U i z ∂p := by
    simp
  simp_rw [hdiag]
  rw [add_comm]

/-- The cross term in the Gaussian Bochner identity is at most the
full Hilbert–Schmidt energy. The constant is dimension-free. -/
theorem divergence_energy_le (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUg : ∀ i, GrowthTwo (U i)) :
    (∫ z, (divergence U z)^2 ∂gaussian ι) ≤
      ∑ i, (∫ z, (U i z)^2 ∂gaussian ι) +
        ∑ i, ∑ j, (∫ z, (partialD j (U i) z)^2 ∂gaussian ι) := by
  rw [divergence_energy_eq U hU hUg]
  let p := gaussian ι
  let A := fun i j : ι => partialD j (U i)
  have hAc (i j : ι) : Continuous (A i j) :=
    (partial_contDiff (k := 1) (hU i) j).continuous
  have hS (i j : ι) : Integrable (fun z => (A i j z)^2) p := by
    simpa only [pow_two] using (((hUg i).first j).mul ((hUg i).first j)).integrable
      ((hAc i j).mul (hAc i j)).measurable
  have hP (i j : ι) : Integrable (fun z => A i j z*A j i z) p :=
    (((hUg i).first j).mul ((hUg j).first i)).integrable ((hAc i j).mul (hAc j i)).measurable
  let R := fun (i j : ι) => ∫ z, (A i j z)^2 ∂p
  have hPoint (i j : ι) : 2*(∫ z, A i j z*A j i z ∂p) ≤ R i j +R j i := by
    dsimp only [R]
    rw [← integral_const_mul, ← integral_add (hS i j) (hS j i)]
    apply integral_mono ((hP i j).const_mul 2) ((hS i j).add (hS j i))
    intro z
    change 2*(A i j z*A j i z) ≤ (A i j z)^2+(A j i z)^2
    nlinarith [sq_nonneg (A i j z-A j i z)]
  have h := sum_le_sum (s := (Finset.univ : Finset ι))
    (fun i _ => sum_le_sum (s := (Finset.univ : Finset ι)) (fun j _ => hPoint i j))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show (∑ i : ι, ∑ j : ι, R j i) = ∑ i : ι, ∑ j : ι, R i j from sum_comm] at h
  apply add_le_add le_rfl
  change (∑ i : ι, ∑ j : ι, ∫ z, A i j z * A j i z ∂p) ≤ ∑ i : ι, ∑ j : ι, R i j
  linarith

/-- Scaled divergence as used by v13, `δρ=ρδ`, controlled by the
undifferentiated field and `ρ∂`. This is the core Gaussian Sobolev
energy estimate, not the later product-induction or force bound. -/
theorem divergence_scaled_energy_le (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUg : ∀ i, GrowthTwo (U i))
    {ρ : ℝ} (hρ : ρ^2 ≤ 1) :
    (∫ z, (ρ*divergence U z)^2 ∂gaussian ι) ≤
      ∑ i, (∫ z, (U i z)^2 ∂gaussian ι) +
        ∑ i, ∑ j, (∫ z, (ρ*partialD j (U i) z)^2 ∂gaussian ι) := by
  have h := mul_le_mul_of_nonneg_left (divergence_energy_le U hU hUg) (sq_nonneg ρ)
  simp_rw [mul_pow, integral_const_mul, ← mul_sum, mul_add] at *
  exact h.trans (add_le_add (mul_le_of_le_one_left
    (sum_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg _)) hρ) le_rfl)


omit [DecidableEq ι] in
theorem growth_of_bound {f : V ι → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ z, |f z| ≤ C) :
    PolyGrowth f :=
  ⟨C,hC,0,fun z => by simpa using hf z⟩

omit [DecidableEq ι] in
/-- Scalar Lipschitz fields have polynomial growth without any tail
assumption. This applies to projected posterior forces and composed
force fields once their Lipschitz bounds have been established. -/
theorem growth_lipschitz {f : V ι → ℝ} {L : NNReal} (hf : LipschitzWith L f) : PolyGrowth f := by
  let C : ℝ := |f 0|+(L:ℝ)
  refine ⟨C,by dsimp [C]; positivity,1,fun z => ?_⟩
  have hL : |f z-f 0| ≤ (L:ℝ)*‖z‖ := by
    simpa only [Real.dist_eq, dist_zero_right] using hf.dist_le_mul z 0
  have h0 : 1 ≤ 1+‖z‖^2 := by linarith [sq_nonneg ‖z‖]
  have hz : ‖z‖ ≤ 1+‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1)]
  simp only [pow_one]
  calc
    _ = |(f z-f 0)+f 0| := by rw [sub_add_cancel]
    _ ≤ |f z-f 0|+|f 0| := abs_add_le _ _
    _ ≤ (L:ℝ)*‖z‖+|f 0| := add_le_add hL le_rfl
    _ ≤ (L:ℝ)*(1+‖z‖^2)+|f 0| * (1+‖z‖^2) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hz L.coe_nonneg)
        (le_mul_of_one_le_right (abs_nonneg _) h0)
    _ = _ := by dsimp [C]; ring

/-- A Lipschitz smooth force component with globally bounded second
partials meets all noncompact IBP envelope requirements. -/
theorem GrowthTwo.of_lipschitz_and_second_bound {f : V ι → ℝ} {L : NNReal} {M : ℝ}
    (hL : LipschitzWith L f) (hM : 0 ≤ M) (h₂ : ∀ i j z, |partialD i (partialD j f) z| ≤ M) :
    GrowthTwo f := by
  refine ⟨growth_lipschitz hL,fun i => growth_of_bound L.coe_nonneg (fun z => ?_),
    fun i j => growth_of_bound hM (h₂ i j)⟩
  have hnorm : ‖basisDir i‖ = 1 := by
    unfold basisDir EuclideanSpace.single
    simp only [PiLp.norm_single,norm_one]
  have hoperator := ContinuousLinearMap.le_opNorm (fderiv ℝ f z) (basisDir i)
  rw [hnorm, mul_one, Real.norm_eq_abs] at hoperator
  exact hoperator.trans (norm_fderiv_le_of_lipschitz ℝ hL)

private theorem partial_divergence (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (i : ι) (z : V ι) :
    partialD i (divergence U) z = divergence (fun j => partialD i (U j)) z + U i z := by
  classical
  change fderiv ℝ (fun x => ∑ j, adjoint j (U j) x) z (basisDir i) = _
  have he : (fun x => ∑ j, adjoint j (U j) x) = ∑ j, adjoint j (U j) := by
    funext x
    simp only [Finset.sum_apply]
  rw [he, fderiv_sum (fun j _ => (adjoint_contDiff (k := 1) (hU j) j).differentiable_one z)]
  simp only [_root_.sum_apply]
  change (∑ j, partialD i (adjoint j (U j)) z) = _
  have hc (j : ι) := partial_adjoint_comm (hU j) i j z
  simp_rw [hc, sum_add_distrib]
  rw [show (∑ j, if j=i then U j z else 0) = U i z by simp]
  rfl

/-- The first scaled Gaussian derivative commutes through scaled
divergence at the cost of the exact coordinate projection ρ² Uᵢ.
There is no integrability or support premise for this pointwise rule. -/
theorem scaled_divergence_commutator (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (ρ : ℝ) (i : ι) (z : V ι) :
    ρ*partialD i (fun x => ρ*divergence U x) z =
      ρ*divergence (fun j x => ρ*partialD i (U j) x) z+ρ^2*U i z := by
  have hdiff : DifferentiableAt ℝ (divergence U) z := by
    unfold divergence
    exact DifferentiableAt.fun_sum (fun j _ => (adjoint_contDiff (k := 1) (hU j) j).differentiable_one z)
  have hconst (f : V ι → ℝ) (hf : DifferentiableAt ℝ f z) (j : ι) :
      partialD j (fun x => ρ*f x) z = ρ*partialD j f z := by
    have hd := hf.hasFDerivAt.const_mul ρ
    unfold partialD
    rw [hd.fderiv, smul_apply, smul_eq_mul]
  have hdiv : divergence (fun j x => ρ*partialD i (U j) x) z =
      ρ*divergence (fun j => partialD i (U j)) z := by
    unfold divergence adjoint
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hconst _ ((partial_contDiff (k := 1) (hU j) i).differentiable_one z) j]
    ring
  rw [hconst _ hdiff i, hdiv, partial_divergence U hU]
  ring

/-- Ordered iterated scaled coordinate derivatives. The indices are
kept as a list; they need not be distinct. -/
def scaledDerivatives (ρ : ℝ) : List ι → (V ι → ℝ) → (V ι → ℝ)
  | [], f => f
  | i::ds, f => fun z => ρ*partialD i (scaledDerivatives ρ ds f) z

/-- The correction list contains one summand per Gaussian derivative
slot. A summand is the corresponding component of the field,
differentiated in all the remaining slots in order. -/
def projectionTerms (ρ : ℝ) : List ι → (ι → V ι → ℝ) → List (V ι → ℝ)
  | [], _ => []
  | i::ds, U => scaledDerivatives ρ ds (U i) ::
      (projectionTerms ρ ds U).map (fun f z => ρ*partialD i f z)

theorem projectionTerms_length (ρ : ℝ) (ds : List ι) (U : ι → V ι → ℝ) :
    (projectionTerms ρ ds U).length = ds.length := by
  induction ds with
  | nil => rfl
  | cons i ds ih => simp [projectionTerms,ih]

private theorem partial_smooth {f : V ι → ℝ} (h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) (i : ι) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (partialD i f) :=
  (h.fderiv_right (m := ((⊤ : ENat) : WithTop ENat)) (by simp)).clm_apply contDiff_const

private theorem adjoint_smooth {f : V ι → ℝ} (h : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) (i : ι) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (adjoint i f) :=
  ((EuclideanSpace.proj i).contDiff.mul h).sub (partial_smooth h i)

private theorem div_smooth (U : ι → V ι → ℝ) (hU : ∀ j, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U j)) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (divergence U) := by
  unfold divergence
  exact ContDiff.sum (fun j _ => adjoint_smooth (hU j) j)

private theorem scaledDerivatives_smooth (ρ : ℝ) (ds : List ι) {f : V ι → ℝ}
    (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (scaledDerivatives ρ ds f) := by
  induction ds with
  | nil => exact hf
  | cons i ds ih =>
    exact contDiff_const.mul (partial_smooth ih i)

private theorem projectionTerms_smooth (ρ : ℝ) (ds : List ι)
    (U : ι → V ι → ℝ) (hU : ∀ j, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U j)) :
    ∀ f ∈ projectionTerms ρ ds U, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f := by
  induction ds with
  | nil => simp [projectionTerms]
  | cons i ds ih =>
    intro f hf
    simp only [projectionTerms,List.mem_cons,List.mem_map] at hf
    rcases hf with h | ⟨g,hg,rfl⟩
    · subst f
      exact scaledDerivatives_smooth ρ ds (hU i)
    · exact contDiff_const.mul (partial_smooth (ih g hg) i)

omit [DecidableEq ι] in
private theorem list_sum_smooth (fs : List (V ι → ℝ)) (hf : ∀ f ∈ fs, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat) fs.sum := by
  induction fs with
  | nil => exact contDiff_const
  | cons f fs ih =>
    simp only [List.sum_cons]
    exact (hf f List.mem_cons_self).add (ih fun g hg => hf g (List.mem_cons_of_mem f hg))

private theorem partial_add (i : ι) {f g : V ι → ℝ} (z : V ι)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    partialD i (f+g) z = partialD i f z+partialD i g z := by
  simp only [partialD,fderiv_add hf hg,add_apply]

private theorem partial_const_mul (i : ι) {f : V ι → ℝ} (z : V ι)
    (hf : DifferentiableAt ℝ f z) (ρ : ℝ) :
    partialD i (fun x => ρ*f x) z = ρ*partialD i f z := by
  have hd := hf.hasFDerivAt.const_mul ρ
  simp only [partialD,hd.fderiv,smul_apply,smul_eq_mul]

private theorem scaled_partial_list_sum (ρ : ℝ) (i : ι) (fs : List (V ι → ℝ))
    (hf : ∀ f ∈ fs, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) :
    (fun z => ρ*partialD i fs.sum z) = (fs.map (fun f z => ρ*partialD i f z)).sum := by
  induction fs with
  | nil => funext z; simp [partialD]
  | cons f fs ih =>
    have hrest (g) (hg : g ∈ fs) := hf g (List.mem_cons_of_mem f hg)
    funext z
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    rw [partial_add _ _ ((hf f List.mem_cons_self).differentiable (by simp) z)
      ((list_sum_smooth fs hrest).differentiable (by simp) z)]
    rw [← congrFun (ih hrest) z]
    ring

/-- Exact higher-order slot-projection rule underlying the Gaussian
Sobolev induction in Appendix A, allowing repeated coordinate
indices. There are exactly n projection summands at order n.
No quantitative Sobolev growth or force-field regularity is assumed
to have already been proved by this algebraic identity. -/
theorem scaled_divergence_iterated_commutator (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U i)) (ρ : ℝ) (ds : List ι) :
    scaledDerivatives ρ ds (fun z => ρ*divergence U z) =
      fun z => ρ*divergence (fun j => scaledDerivatives ρ ds (U j)) z +
        ρ^2*(projectionTerms ρ ds U).sum z := by
  induction ds with
  | nil => simp [scaledDerivatives,projectionTerms]
  | cons i ds ih =>
    let VU : ι → V ι → ℝ := fun j => scaledDerivatives ρ ds (U j)
    let S := (projectionTerms ρ ds U).sum
    have hV (j) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (VU j) := scaledDerivatives_smooth ρ ds (hU j)
    have hS : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) S := list_sum_smooth _ (projectionTerms_smooth ρ ds U hU)
    have hVd (z : V ι) : DifferentiableAt ℝ (fun x => ρ*divergence VU x) z :=
      (contDiff_const.mul (div_smooth VU hV) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) _).differentiable (by simp) z
    have hSd (z : V ι) : DifferentiableAt ℝ (fun x => ρ^2*S x) z :=
      (contDiff_const.mul hS : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) _).differentiable (by simp) z
    funext z
    change ρ*partialD i (scaledDerivatives ρ ds (fun x => ρ*divergence U x)) z = _
    rw [ih]
    change ρ*partialD i ((fun x => ρ*divergence VU x)+(fun x => ρ^2*S x)) z = _
    rw [partial_add _ _ (hVd z) (hSd z), mul_add,
      scaled_divergence_commutator VU (fun j => (hV j).of_le (by simp)) ρ i z,
      partial_const_mul _ _ (hS.differentiable (by simp) z)]
    simp only [scaledDerivatives,projectionTerms,List.sum_cons,Pi.add_apply]
    have h := congrFun (scaled_partial_list_sum ρ i _
      (projectionTerms_smooth ρ ds U hU)) z
    change ρ*partialD i S z = _ at h
    linear_combination (ρ^2)*h

omit [DecidableEq ι] in
private theorem growth_finset_sum {α : Type*} (s : Finset α) (f : α → V ι → ℝ)
    (hf : ∀ j ∈ s, PolyGrowth (f j)) : PolyGrowth (fun z => ∑ j ∈ s, f j z) := by
  induction s using Finset.cons_induction_on with
  | empty => simpa only [sum_empty] using (growth_const (ι := ι) 0)
  | cons a s ha ih =>
    simp_rw [sum_cons]
    exact (hf a (mem_cons_self a s)).add (ih fun j hj => hf j (mem_cons_of_mem hj))

omit [DecidableEq ι] in
private theorem growth_list_sum (fs : List (V ι → ℝ)) (hf : ∀ f ∈ fs, PolyGrowth f) :
    PolyGrowth fs.sum := by
  induction fs with
  | nil => exact growth_const 0
  | cons f fs ih =>
    exact (hf f List.mem_cons_self).add (ih fun g hg => hf g (List.mem_cons_of_mem f hg))

omit [DecidableEq ι] in
private theorem eval_list_sum (fs : List (V ι → ℝ)) (z : V ι) :
    fs.sum z = (fs.map (fun f => f z)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp only [List.sum_cons,List.map_cons,Pi.add_apply,ih]

private theorem list_cauchy (xs : List ℝ) :
    xs.sum^2 ≤ (xs.length : ℝ)*(xs.map (· ^ 2)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      let t : List ℝ := y::ys
      have ht : 0 < (t.length : ℝ) := by simp [t]; positivity
      change (x+t.sum)^2 ≤ ((t.length+1 : ℕ) : ℝ)*(x^2+(t.map (·^2)).sum)
      push_cast
      refine le_of_mul_le_mul_left ?_ ht
      have hm := mul_le_mul_of_nonneg_left ih (show 0 ≤ (t.length : ℝ)+1 by positivity)
      change ((t.length : ℝ)+1)*t.sum^2 ≤
        ((t.length : ℝ)+1)*((t.length : ℝ)*(t.map (· ^ 2)).sum) at hm
      nlinarith [sq_nonneg ((t.length : ℝ)*x-t.sum)]

omit [DecidableEq ι] in
private theorem poly_list_integral_sq (fs : List (V ι → ℝ))
    (hf : ∀ f ∈ fs, PolyGrowth f) (hc : ∀ f ∈ fs, Continuous f) :
    (∫ z, (fs.sum z)^2 ∂gaussian ι) ≤
      (fs.length : ℝ)*(fs.map (fun f => ∫ z, (f z)^2 ∂gaussian ι)).sum := by
  let p := gaussian ι
  have hi (f : V ι → ℝ) (h : f ∈ fs) : Integrable (fun z => (f z)^2) p := by
    simpa only [pow_two] using ((hf f h).mul (hf f h)).integrable
      ((hc f h).mul (hc f h)).measurable
  have h₁ : Integrable (fun z => (fs.sum z)^2) p := by
    have hs := growth_list_sum fs hf
    have hsC : Continuous fs.sum := by
      clear hi hf hs
      induction fs with
      | nil => exact continuous_const
      | cons f gs ih =>
        exact (hc f List.mem_cons_self).add (ih fun g hg => hc g (List.mem_cons_of_mem f hg))
    simpa only [pow_two] using (hs.mul hs).integrable (hsC.mul hsC).measurable
  have h₂ :
      Integrable (fun z => (fs.map (fun f => (f z)^2)).sum) p ∧
      (∫ z, (fs.map (fun f => (f z)^2)).sum ∂p) =
        (fs.map (fun f => ∫ z, (f z)^2 ∂p)).sum := by
    clear h₁ hf hc
    induction fs with
    | nil => simp
    | cons f gs ih =>
      obtain ⟨hgi,hg⟩ := ih (fun g hg => hi g (List.mem_cons_of_mem f hg))
      have hfi := hi f List.mem_cons_self
      simp only [List.map_cons,List.sum_cons]
      exact ⟨hfi.add hgi,(integral_add hfi hgi).trans (congrArg (fun R => (∫ z, (f z)^2 ∂p)+R) hg)⟩
  rw [← h₂.2, ← integral_const_mul]
  apply integral_mono h₁ (h₂.1.const_mul _)
  intro z
  change (fs.sum z)^2 ≤ (fs.length : ℝ)*(fs.map (fun f => (f z)^2)).sum
  rw [eval_list_sum]
  simpa only [List.map_map, Function.comp_def,List.length_map] using
    list_cauchy (fs.map (fun f => f z))

/-- A quantitative Gaussian row-energy bound after any finite list of
scaled derivatives. The projection contribution is controlled by
derivative count times the sum of the projected energies. These are
coordinate-row terms, not the manuscript's all-split operator norms. -/
theorem iterated_divergence_row_energy (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (U i))
    {ρ : ℝ} (hρ : ρ^2 ≤ 1) (ds : List ι)
    (hG : ∀ j, GrowthTwo (scaledDerivatives ρ ds (U j)))
    (hPr : ∀ f ∈ projectionTerms ρ ds U, PolyGrowth f) :
    let W := fun j => scaledDerivatives ρ ds (U j)
    let ps := projectionTerms ρ ds U
    (∫ z, (scaledDerivatives ρ ds (fun x => ρ*divergence U x) z)^2 ∂gaussian ι) ≤
      2*((∑ j, ∫ z, (W j z)^2 ∂gaussian ι) +
        ∑ j, ∑ k, ∫ z, (ρ*partialD k (W j) z)^2 ∂gaussian ι) +
      2*ρ^4*(ds.length : ℝ)*(ps.map (fun f => ∫ z, (f z)^2 ∂gaussian ι)).sum := by
  intro W ps
  let p := gaussian ι
  let A : V ι → ℝ := fun z => ρ*divergence W z
  let R : V ι → ℝ := fun z => ρ^2*ps.sum z
  have hW (j : ι) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (W j) :=
    scaledDerivatives_smooth ρ ds (hU j)
  have hA : PolyGrowth A :=
    (growth_const ρ).mul (growth_finset_sum _ _ (fun j _ => adjoint_growth (hG j).value ((hG j).first j)))
  have hPR (f : V ι → ℝ) (hf : f ∈ ps) : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f :=
    projectionTerms_smooth ρ ds U hU f hf
  have hR : PolyGrowth R := (growth_const (ρ^2)).mul (growth_list_sum ps hPr)
  have hAc : Continuous A := continuous_const.mul (div_smooth W hW).continuous
  have hRc : Continuous R := continuous_const.mul (list_sum_smooth ps hPR).continuous
  have hA2 : Integrable (fun z => (A z)^2) p := by
    simpa only [pow_two] using (hA.mul hA).integrable (hAc.mul hAc).measurable
  have hR2 : Integrable (fun z => (R z)^2) p := by
    simpa only [pow_two] using (hR.mul hR).integrable (hRc.mul hRc).measurable
  have hAR2 : Integrable (fun z => (A z+R z)^2) p := by
    simpa only [pow_two] using ((hA.add hR).mul (hA.add hR)).integrable
      ((hAc.add hRc).mul (hAc.add hRc)).measurable
  have hb : (∫ z, (A z+R z)^2 ∂p) ≤ 2*(∫ z, (A z)^2 ∂p)+2*(∫ z, (R z)^2 ∂p) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hA2.const_mul 2) (hR2.const_mul 2)]
    refine integral_mono hAR2 ((hA2.const_mul 2).add (hR2.const_mul 2)) ?_
    intro z
    change (A z+R z)^2 ≤ 2*(A z)^2+2*(R z)^2
    nlinarith [sq_nonneg (A z-R z)]
  have hAB := divergence_scaled_energy_le W (fun j => (hW j).of_le (by simp)) hG hρ
  have hRB := poly_list_integral_sq ps hPr (fun f hf => (hPR f hf).continuous)
  have he : (∫ z, (R z)^2 ∂p) = ρ^4*(∫ z, (ps.sum z)^2 ∂p) := by
    simp only [R, mul_pow, ← pow_mul, show (2 : ℕ)*2=4 by decide, integral_const_mul]
  simp only [ps,projectionTerms_length] at hRB
  rw [scaled_divergence_iterated_commutator U hU ρ ds]
  change (∫ z, (A z+R z)^2 ∂p) ≤ _
  refine hb.trans (add_le_add (mul_le_mul_of_nonneg_left hAB (by norm_num)) ?_)
  rw [he]
  calc
    _ ≤ 2*(ρ^4*((ds.length : ℝ)*(ps.map (fun f => ∫ z, (f z)^2 ∂p)).sum)) := by
      gcongr
    _ = _ := by ring

end

end ColdStartV13.GaussianSobolevGrowth
