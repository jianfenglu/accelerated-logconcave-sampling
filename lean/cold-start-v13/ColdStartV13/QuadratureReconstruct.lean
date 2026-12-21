import ColdStartV13.QuadratureTail
import ColdStartV13.QuadratureError
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Reconstruction from the actual Chebyshev coefficients

This module closes the separate reconstruction premises in
QuadratureTail. Weierstrass and cosine orthogonality are applied to the
angular pushforward, not to Lebesgue measure on the x interval. No
force-specific derivative bound is assumed proved.
-/

namespace ColdStartV13.QuadratureReconstruct

open ColdStartV13.QuadratureExact ColdStartV13.QuadratureTail
open Finset MeasureTheory Polynomial Polynomial.Chebyshev Set

noncomputable section

private theorem angle_surjective {x : ℝ} (hx : x ∈ QuadratureTail.unitInterval) :
    ∃ t ∈ Icc (0 : ℝ) Real.pi, shiftedNode t = x := by
  refine ⟨Real.arccos (1-2*x), ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
  unfold shiftedNode
  rw [Real.cos_arccos (by linarith [hx.2]) (by linarith [hx.1])]
  ring

private theorem continuous_mode (j : ℕ) : Continuous (mode j) :=
  (Polynomial.continuous _).comp (continuous_const.sub (continuous_const.mul continuous_id))

private theorem continuous_modeSlope (j : ℕ) : Continuous (modeSlope j) :=
  continuous_const.mul ((Polynomial.continuous _).comp
    (continuous_const.sub (continuous_const.mul continuous_id)))

private theorem mode_angle (j : ℕ) (t : ℝ) :
    mode j (shiftedNode t) = Real.cos ((j : ℝ)*t) := by
  rw [mode, shiftedNode, show 1-2*((1-Real.cos t)/2) = Real.cos t by ring, T_real_cos]
  norm_cast

private theorem integral_cosine (j : ℤ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ)*t)) = if j=0 then Real.pi else 0 := by
  by_cases hj : j=0
  · simp [hj]
  rw [ite_eq_right hj]
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  have hd (t : ℝ) : HasDerivAt (fun u => Real.sin ((j : ℝ)*u)/(j : ℝ))
      (Real.cos ((j : ℝ)*t)) t := by
    have h := (Real.hasDerivAt_sin ((j : ℝ)*t)).comp t
      ((hasDerivAt_id t).const_mul (j : ℝ))
    convert h.div_const (j : ℝ) using 1 <;> simp [hjr]
  have hc : Continuous (fun t => Real.cos ((j : ℝ)*t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    (hc.intervalIntegrable _ _)]
  simp [Real.sin_int_mul_pi]

/-- Exact cosine orthogonality on the angular integration interval. -/
theorem cosine_gram (j k : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi, Real.cos ((j : ℝ)*t) * Real.cos ((k : ℝ)*t)) =
      if j = k then (if k=0 then Real.pi else Real.pi/2) else 0 := by
  let a := fun t : ℝ => Real.cos (((j : ℤ)+(k : ℤ) : ℤ)*t)
  let b := fun t : ℝ => Real.cos (((j : ℤ)-(k : ℤ) : ℤ)*t)
  have hmul (t : ℝ) : Real.cos ((j : ℝ)*t) * Real.cos ((k : ℝ)*t) = (a t + b t)/2 := by
    simp only [a,b, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_mul, sub_mul,
      Real.cos_add, Real.cos_sub]
    ring
  have hca : Continuous a := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcb : Continuous b := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  simp_rw [hmul, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add
    (hca.intervalIntegrable _ _) (hcb.intervalIntegrable _ _)]
  simp only [a, b, integral_cosine]
  by_cases h : j=k
  · subst j
    by_cases hk : k=0
    · simp [hk]; ring
    · have hs : (k : ℤ)+(k : ℤ) ≠ 0 := by omega
      simp [hk, hs]
  · have ha : (j : ℤ)+(k : ℤ) ≠ 0 := by omega
    have hb : (j : ℤ)-(k : ℤ) ≠ 0 := by omega
    simp [h, ha, hb]

private theorem poly_to_mode (P : ℝ[X]) : ∃ (m : ℕ) (c : ℕ → ℝ),
    ∀ x : ℝ, P.eval x = ∑ k ∈ Finset.range m, c k * mode k x := by
  let m := P.natDegree+1
  let A : ℝ[X] := C (1/2 : ℝ) - C (1/2 : ℝ) * X
  let Q := P.comp A
  have hA : A.natDegree ≤ 1 := by
    unfold A
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  have hQ : Q.natDegree < m := by
    have h₁ : Q.natDegree ≤ P.natDegree * A.natDegree := natDegree_comp_le
    have h₂ := Nat.mul_le_mul_left P.natDegree hA
    calc
      _ ≤ P.natDegree * A.natDegree := h₁
      _ ≤ P.natDegree := by simpa using h₂
      _ < m := by simp [m]
  have hm : Q ∈ degreeLT ℝ m := by
    rw [mem_degreeLT]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hQ)
  rw [← Sequence.span_degreeLT (chebyshevTsequence ℝ) (by simp),
    show Set.Iio m = (Finset.range m : Set ℕ) by simp,
    Submodule.mem_span_image_finset_iff_exists_fun'] at hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨m, c, fun x => ?_⟩
  have hq := congrArg (eval (1-2*x)) hc.symm
  have ha : A.eval (1-2*x) = x := by simp [A]; ring
  simpa only [Q, eval_comp, ha, eval_finsetSum, eval_smul, smul_eq_mul,
    chebyshevTsequence, mode] using hq

private theorem continuous_angle_comp {E : Type*} [TopologicalSpace E] {g : ℝ → E}
    (hg : ContinuousOn g QuadratureTail.unitInterval) :
    Continuous (fun t => g (shiftedNode t)) := by
  rw [← continuousOn_univ]
  exact hg.comp continuous_shiftedNode.continuousOn (fun t _ => shiftedNode_mem t)

/-- A continuous scalar function whose angular cosine coefficients
vanish is zero on [0,1]. The proof uses Weierstrass and positivity. -/
theorem scalar_eq_zero_of_cosineCoeff_eq_zero (g : ℝ → ℝ)
    (hg : ContinuousOn g QuadratureTail.unitInterval) (hzero : ∀ j, cosineCoeff g j = 0) :
    EqOn g 0 QuadratureTail.unitInterval := by
  let v := fun t => g (shiftedNode t)
  have hcv : Continuous v := continuous_angle_comp hg
  have hpoly (P : ℝ[X]) :
      (∫ t in (0 : ℝ)..Real.pi, P.eval (shiftedNode t)*v t) = 0 := by
    obtain ⟨m,c,hc⟩ := poly_to_mode P
    simp_rw [hc, mode_angle, sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum]
    · apply sum_eq_zero
      intro j _
      rw [intervalIntegral.integral_const_mul]
      exact mul_eq_zero_of_right _ (hzero j)
    · intro j _
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcv)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    (continuous_norm.comp_continuousOn hg)
  let S := ∫ t in (0 : ℝ)..Real.pi, v t ^ 2
  have hSnonneg : 0 ≤ S :=
    intervalIntegral.integral_nonneg_of_forall Real.pi_pos.le (fun t => sq_nonneg (v t))
  have hSz : S = 0 := by
    by_contra hn
    have hSpos : 0 < S := lt_of_le_of_ne hSnonneg (Ne.symm hn)
    let ε := S/(2*(Real.pi*(|K|+1)))
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg ε hε
    have hpv : Continuous (fun t => P.eval (shiftedNode t)*v t) :=
      ((Polynomial.continuous P).comp continuous_shiftedNode).mul hcv
    have hsq : Continuous (fun t => v t ^ 2) := hcv.pow _
    have he : (∫ t in (0 : ℝ)..Real.pi, (P.eval (shiftedNode t)-v t)*v t) = -S := by
      simp_rw [sub_mul, ← pow_two]
      rw [intervalIntegral.integral_sub (hpv.intervalIntegrable _ _)
        (hsq.intervalIntegrable _ _), hpoly, zero_sub]
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => (P.eval (shiftedNode t)-v t)*v t) (a := (0 : ℝ)) (b := Real.pi)
      (C := ε*(|K|+1)) (fun t _ => by
        simp only [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul (hP _ (shiftedNode_mem t)).le
          ((hK ⟨_, shiftedNode_mem t, rfl⟩).trans ?_) (abs_nonneg _) hε.le
        linarith [le_abs_self K])
    rw [he, Real.norm_eq_abs, abs_neg, abs_of_nonneg hSnonneg, sub_zero, abs_of_pos Real.pi_pos] at hi
    have hcancel : (ε*(|K|+1))*Real.pi = S/2 := by
      dsimp [ε]
      field_simp [Real.pi_ne_zero, show |K|+1 ≠ 0 by positivity]
    rw [hcancel] at hi
    linarith
  intro x hx
  by_contra hn
  obtain ⟨t,ht,he⟩ := angle_surjective hx
  have hh : 0 < S := intervalIntegral.integral_pos Real.pi_pos (hcv.pow 2).continuousOn
    (fun s _ => sq_nonneg _) ⟨t,ht,by
      change 0 < g (shiftedNode t)^2
      rw [he]
      exact sq_pos_of_ne_zero hn⟩
  linarith

section Banach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem intervalIntegrable_cosine {f : ℝ → E} (hf : ContinuousOn f QuadratureTail.unitInterval)
    (j : ℕ) :
    IntervalIntegrable (fun t => Real.cos ((j : ℝ)*t) • f (shiftedNode t)) volume 0 Real.pi :=
  ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
    (continuous_angle_comp hf)).intervalIntegrable _ _

/-- Vanishing angular coefficients characterize the zero function
also for real Banach-valued data, by Hahn–Banach separation. -/
theorem eq_zero_of_cosineCoeff_eq_zero (g : ℝ → E)
    (hg : ContinuousOn g QuadratureTail.unitInterval) (hzero : ∀ j, cosineCoeff g j = 0) :
    EqOn g 0 QuadratureTail.unitInterval := by
  intro x hx
  obtain ⟨l,_,hP⟩ := exists_dual_vector'' ℝ (g x)
  have h : EqOn (fun y => l (g y)) 0 QuadratureTail.unitInterval :=
    scalar_eq_zero_of_cosineCoeff_eq_zero _ (l.continuous.comp_continuousOn hg) (fun j => by
      calc
        _ = l (cosineCoeff g j) := by
          simpa only [cosineCoeff, map_smul] using
            (l.intervalIntegral_comp_comm (intervalIntegrable_cosine hg j))
        _ = 0 := by rw [hzero, map_zero])
  exact norm_eq_zero.mp (hP.symm.trans (h hx))

/-- Absolute coefficient summability suffices for the exact Chebyshev
series to reconstruct its continuous Banach-valued input. -/
theorem hasSum_modes_of_summable_coeff (f : ℝ → E)
    (hf : ContinuousOn f QuadratureTail.unitInterval)
    (hs : Summable (fun j => ‖modeCoefficient f j‖))
    {x : ℝ} (hx : x ∈ QuadratureTail.unitInterval) :
    HasSum (fun j => mode j x • modeCoefficient f j) (f x) := by
  classical
  let a := modeCoefficient f
  let w := fun y => ∑' j, mode j y • a j
  have hn : ∀ j y, y ∈ QuadratureTail.unitInterval → ‖mode j y • a j‖ ≤ ‖a j‖ := by
    intro j y hy
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_mode_le_one j hy)
  have hw : ContinuousOn w QuadratureTail.unitInterval :=
    continuousOn_tsum (fun j => ((continuous_mode j).smul continuous_const).continuousOn) hs hn
  have hpoint (y : ℝ) (hy : y ∈ QuadratureTail.unitInterval) :
      Summable (fun j => mode j y • a j) := hs.of_norm_bounded (fun j => hn j y hy)
  have he (k : ℕ) : cosineCoeff w k = cosineCoeff f k := by
    let b := fun (j : ℕ) (t : ℝ) =>
      (Real.cos ((k : ℝ)*t) * Real.cos ((j : ℝ)*t)) • a j
    have e (t : ℝ) : Real.cos ((k : ℝ)*t) • w (shiftedNode t) = ∑' j, b j t := by
      simpa only [w, b, mode_angle, ← mul_smul] using
        ((hpoint _ (shiftedNode_mem t)).tsum_const_smul (Real.cos ((k : ℝ)*t))).symm
    have hb : ∀ j, Continuous (b j) := fun j =>
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).smul continuous_const
    have hI : ∀ j, Integrable (b j) (volume.restrict (Ioc 0 Real.pi)) :=
      fun j => ((hb j).intervalIntegrable 0 Real.pi).1
    have hnorm (j : ℕ) :
        ∫ t in Ioc (0 : ℝ) Real.pi, ‖b j t‖ ≤ Real.pi * ‖a j‖ := by
      have hnorm' : ∀ t, ‖b j t‖ ≤ ‖a j‖ := by
        intro t
        change ‖(Real.cos ((k : ℝ)*t) * Real.cos ((j : ℝ)*t)) • a j‖ ≤ ‖a j‖
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        apply mul_le_of_le_one_left (norm_nonneg _)
        exact (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)).trans
          (by simpa only [one_mul] using Real.abs_cos_le_one ((j : ℝ)*t))
      rw [← intervalIntegral.integral_of_le Real.pi_pos.le]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => ‖b j t‖)
        (a := (0 : ℝ)) (b := Real.pi) (C := ‖a j‖) (fun t _ => by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (b j t))] using hnorm' t)
      rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm] at h
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
    have hS : Summable (fun j => ∫ t in Ioc (0 : ℝ) Real.pi, ‖b j t‖) := by
      apply (hs.mul_left Real.pi).of_norm_bounded
      intro j
      rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg _))]
      exact hnorm j
    have hIeq : (∫ t in (0 : ℝ)..Real.pi, ∑' j, b j t) =
        ∑' j, ∫ t in (0 : ℝ)..Real.pi, b j t := by
      simp only [intervalIntegral.integral_of_le Real.pi_pos.le]
      exact (integral_tsum_of_summable_integral_norm hI hS).symm
    change (∫ t in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ)*t) • w (shiftedNode t)) = cosineCoeff f k
    simp_rw [e, hIeq, b, intervalIntegral.integral_smul_const, cosine_gram]
    rw [tsum_eq_single k]
    · by_cases hk : k=0
      · subst k
        simp only [ite_true, a, modeCoefficient, smul_smul]
        rw [show Real.pi*(1/Real.pi) = 1 by field_simp [Real.pi_ne_zero], one_smul]
      · simp only [ite_true, eq_self, ite_eq_right hk, a, modeCoefficient,
          positiveModeCoefficient, smul_smul]
        rw [show (Real.pi/2)*(2/Real.pi) = 1 by field_simp [Real.pi_ne_zero], one_smul]
    · intro j hj
      simp [Ne.symm hj]
  have hz : EqOn (fun y => w y - f y) 0 QuadratureTail.unitInterval :=
    eq_zero_of_cosineCoeff_eq_zero _ (hw.sub hf) (fun k => by
      unfold cosineCoeff
      simp_rw [smul_sub]
      rw [intervalIntegral.integral_sub (intervalIntegrable_cosine hw k)
        (intervalIntegrable_cosine hf k)]
      exact sub_eq_zero.mpr (he k))
  rw [← sub_eq_zero.mp (hz hx)]
  exact (hpoint x hx).hasSum

private theorem summable_certificate {k : ℕ} (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) QuadratureTail.unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ QuadratureTail.unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ QuadratureTail.unitInterval, ‖f (k+4) x‖ ≤ B) :
    Summable (fun j => ‖modeCoefficient (f 0) j‖) ∧
      Summable (fun (j : ℕ) => 2*(j : ℝ)^2 * ‖modeCoefficient (f 0) j‖) := by
  let N := 2*(k+4)
  let u := fun j => ‖modeCoefficient (f 0) j‖
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hu (j : ℕ) (hj : N ≤ j) : u j ≤ 2*B/(j : ℝ)^(k+4) := by
    have hj0 : 0 < j := by omega
    simpa only [u, modeCoefficient, ite_eq_right (Nat.ne_of_gt hj0)] using
      (positiveModeCoefficient_bound _ f hCont hDer hB hTop hj0 hj)
  have h0 := (absolute_tail_of_majorant (k := k+2) hN u (by positivity : 0 ≤ 2*B)
    (fun j hj => by simpa only [u, Real.norm_of_nonneg (norm_nonneg _), mul_one_div] using hu j hj)).2.1
  have h1 := (absolute_tail_of_majorant (k := k) hN
    (fun (j : ℕ) => 2*(j : ℝ)^2 * u j) (by positivity : 0 ≤ 4*B) (fun j hj => by
      have hj0 : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      rw [Real.norm_of_nonneg (by positivity)]
      calc
        _ ≤ 2*(j : ℝ)^2 * (2*B/(j : ℝ)^(k+4)) :=
          mul_le_mul_of_nonneg_left (hu j hj) (by positivity)
        _ = _ := by
          rw [show k+4 = (k+2)+2 by omega, pow_add]
          field_simp [hj0.ne']; ring)).2.1
  exact ⟨(summable_nat_add_iff N).mp (by simpa only [Nat.add_comm] using h0),
    (summable_nat_add_iff N).mp (by simpa only [Nat.add_comm] using h1)⟩

/-- Under the derivative chain already used for Appendix A coefficient
decay, the actual normalized value and slope series reconstruct f and
its specified derivative, including at both endpoints. -/
theorem reconstruct_from_derivatives {k : ℕ} (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) QuadratureTail.unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ QuadratureTail.unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ QuadratureTail.unitInterval, ‖f (k+4) x‖ ≤ B)
    {x : ℝ} (hx : x ∈ QuadratureTail.unitInterval) :
    HasSum (fun j => mode j x • modeCoefficient (f 0) j) (f 0 x) ∧
    HasSum (fun j => modeSlope j x • modeCoefficient (f 0) j) (f 1 x) := by
  let a := modeCoefficient (f 0)
  let u := fun (j : ℕ) => 2*(j : ℝ)^2 * ‖a j‖
  let S := fun y => ∑' j, mode j y • a j
  let D := fun y => ∑' j, modeSlope j y • a j
  obtain ⟨ha,hu⟩ := summable_certificate f hCont hDer hB hTop
  have hvalue (y : ℝ) (hy : y ∈ QuadratureTail.unitInterval) :
      HasSum (fun j => mode j y • a j) (f 0 y) :=
    hasSum_modes_of_summable_coeff _ (hCont 0 (by omega)) ha hy
  have hbound (j : ℕ) (y : ℝ) (hy : y ∈ QuadratureTail.unitInterval) :
      ‖modeSlope j y • a j‖ ≤ u j := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_modeSlope_le j hy) (norm_nonneg _)
  refine ⟨hvalue _ hx, ?_⟩
  have hD : ContinuousOn D QuadratureTail.unitInterval :=
    continuousOn_tsum (fun j => ((continuous_modeSlope j).smul continuous_const).continuousOn) hu hbound
  have hD_eq : EqOn D (f 1) (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hDiff : HasDerivAt S (D y) y :=
      hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
        (fun j z _ => (mode_hasDerivAt j z).smul_const (a j))
        (fun j z hz => hbound j z (Ioo_subset_Icc_self hz)) hy
        (hvalue _ (Ioo_subset_Icc_self hy)).summable hy
    have heq : f 0 =ᶠ[nhds y] S :=
      (isOpen_Ioo.eventually_mem hy).mono (fun z hz =>
        (hvalue z (Ioo_subset_Icc_self hz)).tsum_eq.symm)
    exact (hDiff.congr_of_eventuallyEq heq).unique
      (hDer 0 (by omega) y (Ioo_subset_Icc_self hy))
  have hEq : EqOn D (f 1) QuadratureTail.unitInterval := hD_eq.of_subset_closure hD
    (hCont 1 (by omega)) Ioo_subset_Icc_self (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  have hh : HasSum (fun j => modeSlope j x • a j) (D x) :=
    (hu.of_norm_bounded (fun j => hbound j x hx)).hasSum
  exact (hEq hx) ▸ hh

/-- Actual finite Chebyshev truncation: the Appendix A value and slope
bounds no longer take value or derivative reconstruction as inputs. -/
theorem truncation_bounds_from_derivatives {M k : ℕ} (hM : 2 ≤ M)
    (hFreq : 2*(k+4) ≤ M) (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) QuadratureTail.unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ QuadratureTail.unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ QuadratureTail.unitInterval, ‖f (k+4) x‖ ≤ B)
    {x : ℝ} (hx : x ∈ QuadratureTail.unitInterval) :
    ‖f 0 x - (∑ j ∈ Finset.range M, mode j x • modeCoefficient (f 0) j)‖ ≤
      (2*B) / ((M-1 : ℕ) : ℝ)^(k+1) ∧
    ‖f 1 x - (∑ j ∈ Finset.range M, modeSlope j x • modeCoefficient (f 0) j)‖ ≤
      (2*(2*B)) / ((M-1 : ℕ) : ℝ)^(k+1) := by
  obtain ⟨hv, hd⟩ := reconstruct_from_derivatives f hCont hDer hB hTop hx
  exact ⟨approximation_remainder_from_reconstruction hM hFreq f hCont hDer hB hTop hx hv,
    slope_remainder_from_reconstruction hM hFreq f hCont hDer hB hTop hx hd⟩

section Rules

open ColdStartV13.Quadrature ColdStartV13.QuadratureError

private def shiftedPolynomial (j : ℕ) : ℝ[X] :=
  (T ℝ (j : ℤ)).comp (C 1 - C 2 * X)

private theorem shiftedPolynomial_natDegree (j : ℕ) :
    (shiftedPolynomial j).natDegree ≤ j := by
  have hf : (C (1 : ℝ) - C 2 * X).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · simp
    · exact (natDegree_mul_le ..).trans (by simp)
  unfold shiftedPolynomial
  calc
    _ ≤ (T ℝ (j : ℤ)).natDegree * (C (1 : ℝ) - C 2 * X).natDegree := natDegree_comp_le
    _ ≤ j := by
      rw [natDegree_T, Int.natAbs_natCast]
      exact (Nat.mul_le_mul_left _ hf).trans_eq (Nat.mul_one _)

private theorem shiftedPolynomial_eval (j : ℕ) (x : ℝ) :
    (shiftedPolynomial j).eval x = mode j x := by
  simp [shiftedPolynomial, mode, eval_comp]

/-- Univariate integration error for the actual manuscript Fejér-II
rule, following from the certified derivative chain alone. -/
theorem fejer_rate_from_derivatives {n M k : ℕ} (hM : 2 ≤ M)
    (hFreq : 2*(k+4) ≤ M) (hdeg : M ≤ order n) (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) QuadratureTail.unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ QuadratureTail.unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ QuadratureTail.unitInterval, ‖f (k+4) x‖ ≤ B) :
    ‖vectorRule n ((order n : ℝ)-1) (f 0) - (∫ x in (0 : ℝ)..1, f 0 x)‖ ≤
      2*((2*B) / ((M-1 : ℕ) : ℝ)^(k+1)) := by
  let a := modeCoefficient (f 0)
  have he := fejer_polyFamily_exact (n := n) (Finset.range M) shiftedPolynomial a
    (fun j hj => (shiftedPolynomial_natDegree j).trans_lt ((mem_range.mp hj).trans_le hdeg))
  apply uniform_error_of_exact (fun i => (fejer_bounds n i).1)
    ((hCont 0 (by omega)).intervalIntegrable_of_Icc zero_le_one)
    ((continuous_polyFamily (Finset.range M) shiftedPolynomial a).intervalIntegrable _ _) he
  intro x hx
  simpa only [polyFamily, shiftedPolynomial_eval, a] using
    (truncation_bounds_from_derivatives hM hFreq f hCont hDer hB hTop hx).1

/-- Univariate integration error for the actual manuscript
Clenshaw–Curtis rule (even order). -/
theorem clenshawCurtis_rate_from_derivatives {n M k : ℕ} (hM : 2 ≤ M)
    (hFreq : 2*(k+4) ≤ M) (hdeg : M ≤ order n + 2) (f : ℕ → ℝ → E)
    (hCont : ∀ q ≤ k+4, ContinuousOn (f q) QuadratureTail.unitInterval)
    (hDer : ∀ q < k+4, ∀ x ∈ QuadratureTail.unitInterval, HasDerivAt (f q) (f (q+1) x) x)
    {B : ℝ} (hB : 0 ≤ B) (hTop : ∀ x ∈ QuadratureTail.unitInterval, ‖f (k+4) x‖ ≤ B) :
    ‖vectorRule n ((order n : ℝ)^2-1) (f 0) - (∫ x in (0 : ℝ)..1, f 0 x)‖ ≤
      2*((2*B) / ((M-1 : ℕ) : ℝ)^(k+1)) := by
  let a := modeCoefficient (f 0)
  have he := clenshawCurtis_polyFamily_exact (n := n) (Finset.range M) shiftedPolynomial a
    (fun j hj => (shiftedPolynomial_natDegree j).trans (by
      have h := mem_range.mp hj
      omega))
  apply uniform_error_of_exact (fun i => (clenshawCurtis_bounds n i).1.le)
    ((hCont 0 (by omega)).intervalIntegrable_of_Icc zero_le_one)
    ((continuous_polyFamily (Finset.range M) shiftedPolynomial a).intervalIntegrable _ _) he
  intro x hx
  simpa only [polyFamily, shiftedPolynomial_eval, a] using
    (truncation_bounds_from_derivatives hM hFreq f hCont hDer hB hTop hx).1

end Rules

end Banach

end

end ColdStartV13.QuadratureReconstruct

