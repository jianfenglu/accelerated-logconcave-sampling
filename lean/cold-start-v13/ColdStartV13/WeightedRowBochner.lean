import ColdStartV13.GaussianSobolev

/-! The compactly supported Gibbs rowwise weighted Bochner identity in
manuscript Eq. (bochner), with the Hessian kept as a bilinear trace. -/

open MeasureTheory Set Filter InnerProductSpace Finset
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V basisDir partialD)
open scoped ENNReal

open private partial_contDiff partial_compact partial_mul partial_swap from ColdStartV13.GaussianSobolev

namespace ColdStartV13.WeightedRowBochner

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def adjoint (W : V ι → ℝ) (i : ι) (f : V ι → ℝ) (z : V ι) : ℝ :=
  partialD i W z * f z - partialD i f z

def divergence (W : V ι → ℝ) (U : ι → V ι → ℝ) (z : V ι) : ℝ :=
  ∑ i, adjoint W i (U i) z

private theorem adjoint_C1 {W f : V ι → ℝ} (hW : ContDiff ℝ 2 W)
    (hf : ContDiff ℝ 2 f) (i : ι) : ContDiff ℝ 1 (adjoint W i f) :=
  ((partial_contDiff (k:=1) hW i).mul (hf.of_le (by norm_num))).sub (partial_contDiff (k:=1) hf i)

private theorem adjoint_support {W f : V ι → ℝ} (hfc : HasCompactSupport f) (i : ι) :
    HasCompactSupport (adjoint W i f) :=
  hfc.mul_left.sub (partial_compact hfc i)

private theorem adjoint_C0 {W f : V ι → ℝ} (hW : ContDiff ℝ 1 W)
    (hf : ContDiff ℝ 1 f) (i : ι) : Continuous (adjoint W i f) :=
  ((partial_contDiff (k:=0) hW i).continuous.mul hf.continuous).sub
    (partial_contDiff (k:=0) hf i).continuous

/-- Compact supports discharge integrability without a global moment
bound on the derivatives of the Gibbs potential. -/
theorem weighted_adjoint_pair (W : V ι → ℝ) (hW : ContDiff ℝ 1 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (i : ι) {f g : V ι → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hfc : HasCompactSupport f) :
    (∫ x, adjoint W i f x * g x ∂gibbs W) =
      ∫ x, f x * partialD i g x ∂gibbs W := by
  let : IsProbabilityMeasure (gibbs W) := isProbabilityMeasure_tilted hZ
  let e := fun x : V ι => Real.exp (-W x)
  let u := fun x : V ι => f x*g x
  have hu : ContDiff ℝ 1 u := hf.mul hg
  have huc : HasCompactSupport u := hfc.mul_right
  have he : ContDiff ℝ 1 e := hW.neg.exp
  have hI1 : Integrable (fun x => partialD i e x * u x) (volume : Measure (V ι)) :=
    ((partial_contDiff (k:=0) he i).continuous.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left
  have hI2 : Integrable (fun x => e x * partialD i u x) (volume : Measure (V ι)) :=
    (he.continuous.mul (partial_contDiff (k:=0) hu i).continuous).integrable_of_hasCompactSupport
      (partial_compact huc i).mul_left
  have hI3 : Integrable (fun x => e x * u x) (volume : Measure (V ι)) :=
    (he.continuous.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hI1 hI2 hI3
    (fun x _ => he.differentiable one_ne_zero x) (fun x _ => hu.differentiable one_ne_zero x)
  have hepart (x : V ι) : partialD i e x = -(e x * partialD i W x) := by
    have hd := ((hW.differentiable one_ne_zero x).hasFDerivAt.neg.exp)
    have hde : HasFDerivAt e _ x := hd
    unfold partialD
    rw [hde.fderiv]
    simp [e,smul_eq_mul]
  change (∫ x, e x * partialD i u x) = -(∫ x, partialD i e x * u x) at h
  simp_rw [hepart,neg_mul,integral_neg,neg_neg] at h
  have hnorm (T : V ι → ℝ) :
      (∫ x, T x ∂gibbs W) = (∫ x, e x * T x)/(∫ x, e x) := by
    rw [gibbs,integral_tilted,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by change e x/(∫ x, e x)*T x = _; ring)
  have htilt (T : V ι → ℝ) (hT : Integrable T (gibbs W)) : Integrable (fun x => e x*T x) :=
    (integrable_tilted_iff hZ _).mp hT
  have hP1 : Integrable (fun x => partialD i W x * u x) (gibbs W) :=
    ((partial_contDiff (k:=0) hW i).continuous.mul hu.continuous).integrable_of_hasCompactSupport huc.mul_left
  have hP2 : Integrable (fun x => partialD i f x * g x) (gibbs W) :=
    ((partial_contDiff (k:=0) hf i).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (partial_compact hfc i).mul_right
  have hP3 : Integrable (fun x => f x * partialD i g x) (gibbs W) :=
    (hf.continuous.mul (partial_contDiff (k:=0) hg i).continuous).integrable_of_hasCompactSupport hfc.mul_right
  have huD (x : V ι) : partialD i u x = partialD i f x*g x+f x*partialD i g x :=
    partial_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x) i
  have h0 : (∫ x, partialD i u x ∂gibbs W) = ∫ x, partialD i W x*u x ∂gibbs W := by
    rw [hnorm,hnorm]
    simpa only [mul_assoc] using congrArg (fun v : ℝ => v/(∫ x, e x)) h
  simp_rw [huD] at h0
  rw [integral_add hP2 hP3] at h0
  have hp (x : V ι) : adjoint W i f x*g x = partialD i W x*u x-partialD i f x*g x := by
    dsimp [adjoint,u]
    ring
  simp_rw [hp]
  rw [integral_sub hP1 hP2]
  linarith

theorem weighted_adjoint_comm (W : V ι → ℝ) (hW : ContDiff ℝ 2 W) {f : V ι → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : ι) (z : V ι) :
    partialD i (adjoint W j f) z =
      adjoint W j (partialD i f) z + partialD i (partialD j W) z * f z := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hD := (((partial_contDiff (k:=1) hW j).differentiable_one z).hasFDerivAt.mul
    (hf1.differentiable_one z).hasFDerivAt).sub
    ((partial_contDiff (k:=1) hf j).differentiable_one z).hasFDerivAt
  have hE : HasFDerivAt (adjoint W j f) _ z := hD
  simp only [partialD, hE.fderiv,sub_apply,add_apply,
    smul_apply,smul_eq_mul]
  change partialD j W z * partialD i f z + f z * partialD i (partialD j W) z -
    partialD i (partialD j f) z = adjoint W j (partialD i f) z +
    partialD i (partialD j W) z * f z
  rw [partial_swap hf]
  unfold adjoint
  ring

private theorem weighted_adjoint_pair_cross (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (i j : ι) {f g : V ι → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ z, adjoint W i f z*adjoint W j g z ∂gibbs W) =
      (∫ z, partialD j f z*partialD i g z ∂gibbs W) +
      ∫ z, f z*(partialD i (partialD j W) z*g z) ∂gibbs W := by
  let p := gibbs W
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hZ
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 := partial_contDiff (k:=1) hg i
  have hgi := partial_compact hgc i
  rw [weighted_adjoint_pair W hW1 hZ i hf1 (adjoint_C1 hW hg j) hfc]
  simp_rw [weighted_adjoint_comm W hW hg, mul_add]
  have ha : Integrable (fun z => f z*adjoint W j (partialD i g) z) p :=
    (hf.continuous.mul (adjoint_C0 hW1 hg1 j)).integrable_of_hasCompactSupport hfc.mul_right
  have hb : Integrable (fun z => f z*(partialD i (partialD j W) z*g z)) p :=
    ((hf.continuous.mul
      ((partial_contDiff (k:=0) (partial_contDiff (k:=1) hW j) i).continuous.mul hg.continuous))
      |>.integrable_of_hasCompactSupport hfc.mul_right)
  rw [integral_add ha hb]
  have h := weighted_adjoint_pair W hW1 hZ j hg1 hf1 hgi
  have he (z : V ι) : f z * adjoint W j (partialD i g) z = adjoint W j (partialD i g) z*f z :=
    mul_comm _ _
  simp_rw [he]
  rw [h]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)

set_option maxHeartbeats 400000 in
/-- Exact Hessian/trace identity for one row on a normalized smooth
weighted law. Sum over rows to get the manuscript's matrix convention. -/
theorem weighted_row_bochner_eq (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUc : ∀ i, HasCompactSupport (U i)) :
    (∫ z, (divergence W U z)^2 ∂gibbs W) =
      ∑ i, ∑ j, ((∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂gibbs W) +
        ∫ z, partialD j (U i) z*partialD i (U j) z ∂gibbs W) := by
  classical
  let p := gibbs W
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hZ
  let A := fun i => adjoint W i (U i)
  have hF (i j : ι) : Integrable (fun z => A i z*A j z) p := by
    have hC (k : ι) : Continuous (A k) := (adjoint_C1 hW (hU k) k).continuous
    exact ((hC i).mul (hC j)).integrable_of_hasCompactSupport (adjoint_support (hUc i) i).mul_right
  have hI (i : ι) : Integrable (fun z => ∑ j, A i z*A j z) p :=
    integrable_finsetSum _ (fun j _ => hF i j)
  change (∫ z, (∑ i, A i z)^2 ∂p) = _
  simp_rw [pow_two,sum_mul,mul_sum]
  rw [integral_finsetSum Finset.univ (fun i _ => hI i)]
  have hSum (i : ι) : (∫ z, ∑ j, A i z*A j z ∂p) =
      ∑ j, ∫ z, A i z*A j z ∂p := integral_finsetSum Finset.univ (fun j _ => hF i j)
  simp_rw [hSum]
  have hA (i j : ι) : (∫ z, A i z*A j z ∂p) =
      ((∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂p) +
       ∫ z, partialD j (U i) z*partialD i (U j) z ∂p) :=
    (weighted_adjoint_pair_cross W hW hZ i j (hU i) (hU j) (hUc i) (hUc j)).trans (add_comm _ _)
  simp_rw [hA]
  rfl

/-- The trace term is bounded by the full Hilbert–Schmidt square, with
the exact Hessian term unchanged. -/
theorem weighted_row_bochner_le (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (U : ι → V ι → ℝ)
    (hU : ∀ i, ContDiff ℝ 2 (U i)) (hUc : ∀ i, HasCompactSupport (U i)) :
    (∫ z, (divergence W U z)^2 ∂gibbs W) ≤
      (∑ i, ∑ j, ∫ z, U i z*(partialD i (partialD j W) z*U j z) ∂gibbs W) +
      ∑ i, ∑ j, ∫ z, (partialD j (U i) z)^2 ∂gibbs W := by
  rw [weighted_row_bochner_eq W hW hZ U hU hUc]
  simp only [sum_add_distrib]
  apply add_le_add le_rfl
  let p := gibbs W
  let : IsProbabilityMeasure p := isProbabilityMeasure_tilted hZ
  let D := fun i j : ι => partialD j (U i)
  have hc (i j : ι) : Continuous (D i j) := (partial_contDiff (k:=1) (hU i) j).continuous
  have hs (i j : ι) : HasCompactSupport (D i j) := partial_compact (hUc i) j
  have hS (i j : ι) : Integrable (fun z => (D i j z)^2) p := by
    have hh : Integrable (fun z => D i j z*D i j z) p :=
      ((hc i j).mul (hc i j)).integrable_of_hasCompactSupport (hs i j).mul_right
    simpa only [pow_two] using hh
  have hP (i j : ι) : Integrable (fun z => D i j z*D j i z) p :=
    ((hc i j).mul (hc j i)).integrable_of_hasCompactSupport (hs i j).mul_right
  let R := fun i j : ι => ∫ z, (D i j z)^2 ∂p
  have hPoint (i j : ι) : 2*(∫ z, D i j z*D j i z ∂p) ≤ R i j+R j i := by
    dsimp only [R]
    rw [← integral_const_mul, ← integral_add (hS i j) (hS j i)]
    apply integral_mono ((hP i j).const_mul 2) ((hS i j).add (hS j i))
    intro z
    change 2*(D i j z*D j i z) ≤ (D i j z)^2+(D j i z)^2
    nlinarith [sq_nonneg (D i j z-D j i z)]
  have h := sum_le_sum (s:=Finset.univ) (fun i _ =>
    sum_le_sum (s:=Finset.univ) (fun j _ => hPoint i j))
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [show (∑ i : ι, ∑ j : ι, R j i) = ∑ i : ι, ∑ j : ι, R i j from sum_comm] at h
  change (∑ i : ι, ∑ j : ι, ∫ z, D i j z * D j i z ∂p) ≤ ∑ i : ι, ∑ j : ι, R i j
  linarith

/-- Matrix-row version of v13 Eq. (bochner), in orthonormal coordinates.
The first sum is the weighted Hessian contraction and the second is
the signed derivative trace (not the Frobenius square). -/
theorem weighted_matrix_bochner {σ : Type*} [Fintype σ]
    (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (R : σ → ι → V ι → ℝ)
    (hR : ∀ k i, ContDiff ℝ 2 (R k i)) (hRc : ∀ k i, HasCompactSupport (R k i)) :
    (∑ k, ∫ z, (divergence W (R k) z)^2 ∂gibbs W) =
      ∑ k, ∑ i, ∑ j, ((∫ z, R k i z*(partialD i (partialD j W) z*R k j z) ∂gibbs W) +
        ∫ z, partialD j (R k i) z*partialD i (R k j) z ∂gibbs W) := by
  exact sum_congr rfl (fun k _ => weighted_row_bochner_eq W hW hZ (R k) (hR k) (hRc k))

theorem weighted_matrix_bochner_le {σ : Type*} [Fintype σ]
    (W : V ι → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V ι)))
    (R : σ → ι → V ι → ℝ)
    (hR : ∀ k i, ContDiff ℝ 2 (R k i)) (hRc : ∀ k i, HasCompactSupport (R k i)) :
    (∑ k, ∫ z, (divergence W (R k) z)^2 ∂gibbs W) ≤
      ∑ k, ((∑ i, ∑ j, ∫ z, R k i z*(partialD i (partialD j W) z*R k j z) ∂gibbs W) +
        ∑ i, ∑ j, ∫ z, (partialD j (R k i) z)^2 ∂gibbs W) := by
  exact sum_le_sum (fun k _ => weighted_row_bochner_le W hW hZ (R k) (hR k) (hRc k))

end
end ColdStartV13.WeightedRowBochner
