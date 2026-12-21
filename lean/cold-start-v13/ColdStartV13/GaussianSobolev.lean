import ColdStartV13.GaussianGibbsIBP
import ColdStartV13.Reuse.Samplinglib.IsotropicGaussianDensity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Tactic.LinearCombination

/-!
# Gaussian divergence energy for Appendix A

The sign of the Gaussian divergence is the manuscript's adjoint
convention, `δ_i f = z_i f - ∂_i f`. This module proves the commutator
and vector-field Gaussian Bochner identity from integration by parts,
then obtains the dimension-free scaled L² bound. The test-field
class here is C² with compact support.
-/

namespace ColdStartV13.GaussianSobolev

open MeasureTheory ProbabilityTheory Set Filter InnerProductSpace Finset
open ColdStartV13.GaussianGibbsIBP
open scoped ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev V (ι : Type*) [Fintype ι] := EuclideanSpace ℝ ι

def basisDir (i : ι) : V ι := EuclideanSpace.single i (1 : ℝ)
def potential (z : V ι) : ℝ := (1/2)*‖z‖^2
def gaussian (ι : Type*) [Fintype ι] : Measure (V ι) :=
  gibbs (potential (ι := ι))

def partialD (i : ι) (f : V ι → ℝ) (z : V ι) : ℝ :=
  fderiv ℝ f z (basisDir i)

def adjoint (i : ι) (f : V ι → ℝ) (z : V ι) : ℝ :=
  z i*f z-partialD i f z

def divergence (U : ι → V ι → ℝ) (z : V ι) : ℝ :=
  ∑ i, adjoint i (U i) z

omit [DecidableEq ι] in
private theorem potential_contDiff : ContDiff ℝ 2 (potential (ι := ι)) :=
  contDiff_const.mul (contDiff_norm_sq ℝ)

omit [DecidableEq ι] in
private theorem integral_gauss_pow (b : ℝ) (hb : 0 < b) :
    Integrable (fun z : V ι => Real.exp (-b*‖z‖^2)) (volume : Measure (V ι)) := by
  have hi := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (b : ℂ)) (by simpa using hb) 0 (0 : V ι)
  have hre := Complex.reCLM.integrable_comp hi
  simpa only [ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.reCLM_apply,
    zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    Complex.exp_ofReal_re] using hre

omit [DecidableEq ι] in
private theorem partition_integrable :
    Integrable (fun z : V ι => Real.exp (-potential z)) (volume : Measure (V ι)) := by
  convert integral_gauss_pow (ι := ι) (1/2) (by norm_num) using 2
  unfold potential
  ring

omit [DecidableEq ι] in
instance gaussian_probability : IsProbabilityMeasure (gaussian ι) :=
  isProbabilityMeasure_tilted (partition_integrable (ι := ι))

omit [DecidableEq ι] in
private theorem norm_sq_integrable :
    Integrable (fun z : V ι => ‖z‖^2) (gaussian ι) := by
  unfold gaussian gibbs
  apply (integrable_tilted_iff (partition_integrable (ι := ι)) _).mpr
  have hi := (integral_gauss_pow (ι := ι) (1/4) (by norm_num)).const_mul 4
  have hm : Measurable (fun z : V ι => Real.exp (-potential z)*‖z‖^2) := by
    unfold potential
    fun_prop
  refine hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  let a := ‖z‖^2
  have ha : 0 ≤ a := sq_nonneg _
  have h := Real.add_one_le_exp (a/4)
  have hh : a ≤ 4*Real.exp (a/4) := by linarith
  change ‖Real.exp (-((1/2)*a))*a‖ ≤ 4*Real.exp (-(1/4)*a)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) ha)]
  calc
    _ ≤ Real.exp (-((1/2)*a))*(4*Real.exp (a/4)) := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)
    _ = _ := by rw [mul_left_comm, ← Real.exp_add]; congr 1; congr 1; ring

omit [DecidableEq ι] in
/-- The normalized quadratic-density convention is the standard
Gaussian already used by the sampler's noise laws. -/
theorem gaussian_eq_stdGaussian : gaussian ι = stdGaussian (V ι) := by
  let w : V ι → ℝ := fun z => Real.exp (-potential z)
  let c := ((Real.sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ (V ι)
  let Z := ∫ z, w z ∂(volume : Measure (V ι))
  have hStd0 := Reuse.Samplinglib.IsotropicGaussianDensity.map_sqrt_smul_stdGaussian_eq_withDensity
    (E := V ι) 1 zero_lt_one
  have hStd : stdGaussian (V ι) =
      (volume : Measure (V ι)).withDensity (fun z => ENNReal.ofReal (c*w z)) := by
    have he (z : V ι) : -‖z‖^2/2 = -potential z := by unfold potential; ring
    simpa only [Real.sqrt_one, one_smul, Measure.map_id', mul_one, he, c, w] using hStd0
  have hwi : Integrable w (volume : Measure (V ι)) := partition_integrable
  have hcw : Integrable (fun z => c*w z) (volume : Measure (V ι)) := hwi.const_mul c
  have hcn : 0 ≤ c := by dsimp [c]; positivity
  have hmass := measure_univ (μ := stdGaussian (V ι))
  rw [hStd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hcw (ae_of_all _ fun z => mul_nonneg hcn (Real.exp_nonneg _)),
    integral_const_mul] at hmass
  have hZ : 0 < Z := integral_exp_pos hwi
  have hcZ : c*Z = 1 := by
    change ENNReal.ofReal (c*Z) = 1 at hmass
    simpa only [ENNReal.toReal_ofReal (mul_nonneg hcn hZ.le), ENNReal.toReal_one] using
      congrArg ENNReal.toReal hmass
  have hc : c = 1/Z := (eq_div_iff hZ.ne').mpr hcZ
  rw [hStd]
  unfold gaussian gibbs Measure.tilted
  congr 1
  funext z
  have hw : Real.exp (-potential z) = w z := rfl
  rw [hc, hw]
  congr 1
  ring

private theorem potential_partial (z : V ι) (i : ι) :
    fderiv ℝ potential z (basisDir i) = z i := by
  unfold potential
  rw [fderiv_const_mul (hasStrictFDerivAt_norm_sq z).differentiableAt, fderiv_norm_sq_apply]
  simp [smul_apply, two_smul, innerSL_apply_apply, basisDir, EuclideanSpace.inner_single_right]
  ring

omit [DecidableEq ι] in
private theorem coord_memLp (i : ι) :
    MemLp (fun z : V ι => z i) 2 (gaussian ι) := by
  refine (memLp_two_iff_integrable_sq (EuclideanSpace.proj i).continuous.aestronglyMeasurable).2 ?_
  refine (norm_sq_integrable (ι := ι)).mono' (by fun_prop) (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)

private theorem partial_contDiff {k : ℕ} {f : V ι → ℝ}
    (hf : ContDiff ℝ (k+1 : ℕ) f) (i : ι) :
    ContDiff ℝ k (partialD i f) :=
  (hf.fderiv_right (m := k) (by norm_cast)).clm_apply contDiff_const

private theorem partial_compact {f : V ι → ℝ} (hf : HasCompactSupport f) (i : ι) :
    HasCompactSupport (partialD i f) :=
  hf.fderiv_apply ℝ (basisDir i)

private theorem adjoint_contDiff {k : ℕ} {f : V ι → ℝ}
    (hf : ContDiff ℝ (k+1 : ℕ) f) (i : ι) :
    ContDiff ℝ k (adjoint i f) :=
  ((EuclideanSpace.proj i).contDiff.mul (hf.of_le (by norm_cast;omega))).sub
    (partial_contDiff hf i)

private theorem adjoint_compact {f : V ι → ℝ} (hf : HasCompactSupport f) (i : ι) :
    HasCompactSupport (adjoint i f) :=
  hf.mul_left.sub (partial_compact hf i)

private theorem partial_mul {f g : V ι → ℝ} {z : V ι}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (i : ι) :
    partialD i (fun x => f x*g x) z = partialD i f z*g z + f z*partialD i g z := by
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold partialD
  change fderiv ℝ (f*g) z (basisDir i) = _
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- Gaussian adjunction, for the manuscript's sign convention, on
compactly supported test functions (all integrability is discharged). -/
theorem adjoint_pair (i : ι) {f g : V ι → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) (_hgc : HasCompactSupport g) :
    (∫ z, adjoint i f z*g z ∂gaussian ι) =
      ∫ z, f z*partialD i g z ∂gaussian ι := by
  let W : V ι → ℝ := potential
  let p := gaussian ι
  let u : V ι → ℝ := fun z => f z*g z
  have hu : ContDiff ℝ 1 u := hf.mul hg
  have huc : HasCompactSupport u := hfc.mul_right
  have hW : Differentiable ℝ W := potential_contDiff.differentiable (by norm_num)
  have hiW : MemLp (fun z => fderiv ℝ W z (basisDir i)) 2 p := by
    simpa only [W,potential_partial] using coord_memLp i
  have hUd : Integrable (partialD i u) p :=
    ((partial_contDiff (k := 0) hu i).continuous.integrable_of_hasCompactSupport (partial_compact huc i))
  have hU2 : MemLp u 2 p := hu.continuous.memLp_of_hasCompactSupport huc
  have h := integral_fderiv_eq_integral_score_mul W u (basisDir i) hW
    (hu.differentiable one_ne_zero) partition_integrable hiW hU2 hUd
  change (∫ z, partialD i u z ∂p) = ∫ z, fderiv ℝ W z (basisDir i)*u z ∂p at h
  have hU (z : V ι) : partialD i u z = partialD i f z*g z+f z*partialD i g z :=
    partial_mul (hf.differentiable one_ne_zero z) (hg.differentiable one_ne_zero z) i
  simp_rw [hU,W,potential_partial,u] at h
  have h1 : Integrable (fun z => partialD i f z*g z) p :=
    (((partial_contDiff (k := 0) hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      ((partial_compact hfc i).mul_right))
  have h2 : Integrable (fun z => f z*partialD i g z) p :=
    ((hf.continuous.mul (partial_contDiff (k := 0) hg i).continuous).integrable_of_hasCompactSupport
      hfc.mul_right)
  have h3 : Integrable (fun z => z i*(f z*g z)) p :=
    (((EuclideanSpace.proj i).continuous.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left)
  rw [integral_add h1 h2] at h
  change (∫ z, adjoint i f z*g z ∂p) = _
  simp_rw [adjoint,sub_mul,mul_assoc]
  rw [integral_sub h3 h1]
  linarith

/-- Gaussian divergence product rule, with the sign matching
Appendix A: `(δU)V = δ(UV) + U·∇V`. -/
theorem divergence_mul_test (U : ι → V ι → ℝ) (f : V ι → ℝ) (z : V ι)
    (hU : ∀ i, DifferentiableAt ℝ (U i) z) (hf : DifferentiableAt ℝ f z) :
    divergence U z*f z =
      divergence (fun i x => U i x*f x) z + ∑ i, U i z*partialD i f z := by
  unfold divergence
  rw [sum_mul, ← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  unfold adjoint
  rw [partial_mul (hU i) hf]
  ring

private theorem partial_coord (i j : ι) (z : V ι) :
    partialD i (fun x : V ι => x j) z = if j=i then 1 else 0 := by
  let P : V ι →L[ℝ] ℝ := EuclideanSpace.proj j
  change fderiv ℝ P z (basisDir i) = _
  rw [P.fderiv]
  exact PiLp.single_apply 2 ℝ i 1 j

private theorem partial_swap {f : V ι → ℝ} (hf : ContDiff ℝ 2 f) (i j : ι) (z : V ι) :
    partialD i (partialD j f) z = partialD j (partialD i f) z := by
  have hd (a b : ι) :
      partialD a (partialD b f) z = fderiv ℝ (fderiv ℝ f) z (basisDir a) (basisDir b) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (basisDir b)
    have hh := L.hasFDerivAt.comp z ((hf.fderiv_right (m := 1) (by norm_num)).differentiable_one z).hasFDerivAt
    change fderiv ℝ (L ∘ fderiv ℝ f) z (basisDir a) = _
    rw [hh.fderiv]
    rfl
  rw [hd i j, hd j i]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2)).eq _ _

/-- The exact Gaussian commutator `[∂ᵢ,δⱼ]=1_{i=j}` on test
functions. This term is the projection term in Appendix A. -/
theorem partial_adjoint_comm {f : V ι → ℝ} (hf : ContDiff ℝ 2 f)
    (i j : ι) (z : V ι) :
    partialD i (adjoint j f) z = adjoint j (partialD i f) z + if j=i then f z else 0 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hd : DifferentiableAt ℝ (partialD j f) z :=
    (partial_contDiff (k := 1) hf j).differentiable_one z
  let P : V ι →L[ℝ] ℝ := EuclideanSpace.proj j
  let g : V ι → ℝ := fun x => x j
  have hcoord : DifferentiableAt ℝ g z := P.differentiableAt
  have hprod := hcoord.hasFDerivAt.mul (hf1.differentiable_one z).hasFDerivAt
  have h := hprod.sub hd.hasFDerivAt
  change fderiv ℝ (g*f - partialD j f) z (basisDir i) = _
  rw [h.fderiv]
  simp only [sub_apply, add_apply,
    smul_apply, smul_eq_mul]
  change z j*partialD i f z + f z * partialD i (fun x : V ι => x j) z -
    partialD i (partialD j f) z = _
  rw [partial_coord, partial_swap hf]
  unfold adjoint
  split <;> ring

private theorem adjoint_pair_cross (i j : ι) {f g : V ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ z, adjoint i f z*adjoint j g z ∂gaussian ι) =
      (∫ z, partialD j f z*partialD i g z ∂gaussian ι) +
        if j=i then (∫ z, f z*g z ∂gaussian ι) else 0 := by
  classical
  let p := gaussian ι
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hgi := partial_contDiff (k := 1) hg i
  have hgic := partial_compact hgc i
  rw [adjoint_pair i hf1 (adjoint_contDiff (k := 1) hg j) hfc (adjoint_compact hgc j)]
  simp_rw [partial_adjoint_comm hg, mul_add]
  have ha : Integrable (fun z => f z*adjoint j (partialD i g) z) p :=
    (hf.continuous.mul (adjoint_contDiff (k := 0) hgi j).continuous).integrable_of_hasCompactSupport
      hfc.mul_right
  have hb : Integrable (fun z => f z*(if j=i then g z else 0)) p := by
    split
    · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hfc.mul_right
    · simp
  rw [integral_add ha hb]
  have hcross := adjoint_pair j hgi hf1 hgic hfc
  simp_rw [mul_comm] at hcross
  have he : (∫ z, partialD i g z * partialD j f z ∂p) =
      ∫ z, partialD j f z * partialD i g z ∂p :=
    integral_congr_ae (ae_of_all _ (fun z => mul_comm _ _))
  rw [hcross,he]
  by_cases hj : j=i <;> simp [hj,p]

/-- The vector-field Gaussian Bochner identity on the normalized
quadratic density, written in orthonormal coordinates. -/
theorem divergence_energy_eq (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUc : ∀ i, HasCompactSupport (U i)) :
    (∫ z, (divergence U z)^2 ∂gaussian ι) =
      ∑ i, (∫ z, (U i z)^2 ∂gaussian ι) +
        ∑ i, ∑ j, (∫ z, partialD j (U i) z * partialD i (U j) z ∂gaussian ι) := by
  classical
  let p := gaussian ι
  let A := fun i : ι => adjoint i (U i)
  have hF (i j : ι) : Integrable (fun z => A i z*A j z) p := by
    have hC (k : ι) : Continuous (A k) := (adjoint_contDiff (k := 1) (hU k) k).continuous
    exact ((hC i).mul (hC j)).integrable_of_hasCompactSupport (adjoint_compact (hUc i) i).mul_right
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
    adjoint_pair_cross i j (hU i) (hU j) (hUc i) (hUc j)
  simp_rw [hCross, sum_add_distrib]
  have hdiag (i : ι) :
      (∑ j : ι, if j=i then ∫ z, U i z*U j z ∂p else 0) = ∫ z, U i z*U i z ∂p := by
    simp
  simp_rw [hdiag]
  rw [add_comm]

/-- The cross term in the Gaussian Bochner identity is at most the
full Hilbert–Schmidt energy. The constant is dimension-free. -/
theorem divergence_energy_le (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUc : ∀ i, HasCompactSupport (U i)) :
    (∫ z, (divergence U z)^2 ∂gaussian ι) ≤
      ∑ i, (∫ z, (U i z)^2 ∂gaussian ι) +
        ∑ i, ∑ j, (∫ z, (partialD j (U i) z)^2 ∂gaussian ι) := by
  rw [divergence_energy_eq U hU hUc]
  let p := gaussian ι
  let A := fun i j : ι => partialD j (U i)
  have hAc (i j : ι) : Continuous (A i j) :=
    (partial_contDiff (k := 1) (hU i) j).continuous
  have hS (i j : ι) : Integrable (fun z => (A i j z)^2) p := by
    have hc : HasCompactSupport (A i j) := partial_compact (hUc i) j
    have hh : Integrable ((A i j)*(A i j)) p :=
      ((hAc i j).mul (hAc i j)).integrable_of_hasCompactSupport
        (hc.mul_right (f' := A i j))
    exact hh.congr (ae_of_all _ (fun z => (pow_two (A i j z)).symm))
  have hP (i j : ι) : Integrable (fun z => A i j z*A j i z) p :=
    ((hAc i j).mul (hAc j i)).integrable_of_hasCompactSupport (partial_compact (hUc i) j).mul_right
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
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUc : ∀ i, HasCompactSupport (U i))
    {ρ : ℝ} (hρ : ρ^2 ≤ 1) :
    (∫ z, (ρ*divergence U z)^2 ∂gaussian ι) ≤
      ∑ i, (∫ z, (U i z)^2 ∂gaussian ι) +
        ∑ i, ∑ j, (∫ z, (ρ*partialD j (U i) z)^2 ∂gaussian ι) := by
  have h := mul_le_mul_of_nonneg_left (divergence_energy_le U hU hUc) (sq_nonneg ρ)
  simp_rw [mul_pow, integral_const_mul, ← mul_sum, mul_add] at *
  exact h.trans (add_le_add (mul_le_of_le_one_left
    (sum_nonneg (fun i _ => integral_nonneg fun _ => sq_nonneg _)) hρ) le_rfl)

end

end ColdStartV13.GaussianSobolev

