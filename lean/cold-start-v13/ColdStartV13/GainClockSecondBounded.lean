import ColdStartV13.GainClockSecondEnergy
import ColdStartV13.GainClockBochnerBounded

/-! Gaussian product integrability and the quantitative integrated
second-clock estimate from explicit regularity and coefficient caps. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
namespace ColdStartV13.GainClockSecondBounded
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainClockGaussianQuadratic ColdStartV13.GainClockSecondEnergy
open ColdStartV13.GainClockBochnerBounded

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open private partial_mul partial_contDiff adjoint_growth growth_finset_sum from ColdStartV13.GaussianSobolevGrowth

set_option maxHeartbeats 1300000 in
/-- A second-clock bound with no ambient dimension in its constants.
The remaining physical task is to bound the three displayed
coefficient energies by the corresponding split/HS estimates. -/
theorem second_clock_tested_energy_bounded (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ)
    (hm : ∀ i j, ContDiff ℝ 2 (m i j)) (hk : ∀ j, ContDiff ℝ 2 (k j))
    {B : ℝ} (hB : 0≤B)
    (hT0 : ∀ i w,|meanField m k i w|≤B)
    (hT1 : ∀ i j w,|partialD j (meanField m k i) w|≤B)
    (hA0 : ∀ i j w,|mixedCoeff m k w i j|≤B) :
    let Γ := stdGaussian (V ι)
    Integrable (fun p : V ι×V ι => (mark m k p.1 p.2)^2) (Γ.prod Γ) ∧
    (∫ p : V ι×V ι, (mark m k p.1 p.2)^2 ∂(Γ.prod Γ)) ≤
      ((∑ i, ∫ w, (meanField m k i w)^2 ∂Γ) +
        (∑ i, ∑ j, ∫ w, (partialD j (meanField m k i) w)^2 ∂Γ)) +
        2*(∑ i, ∑ j, ∫ w, (mixedCoeff m k w i j)^2 ∂Γ) := by
  intro Γ
  let T := meanField m k
  let A := fun i j w => mixedCoeff m k w i j
  let v := fun (w : V ι) => 2*(∑ i,∑ j, (A i j w)^2)
  let J := fun w => (divergence T w)^2+v w
  let f := fun p : V ι×V ι => (mark m k p.1 p.2)^2
  have hT (i : ι) : ContDiff ℝ 2 (T i) :=
    ContDiff.sum (s:=univ) (fun j _ => (hk j).mul (hm i j))
  have hA (i j : ι) : Continuous (A i j) :=
    continuous_finsetSum _ (fun l _ => (hm l i).continuous.mul
      ((partial_contDiff (k:=1) (hk j) l).continuous))
  have hAdjC {u : V ι→ℝ} (hu : ContDiff ℝ 2 u) (i : ι) :
      Continuous (adjoint i u) :=
    ((EuclideanSpace.proj i).continuous.mul hu.continuous).sub
      (partial_contDiff (k:=1) hu i).continuous
  have hDC : Continuous (divergence T) := continuous_finsetSum _ (fun i _ => hAdjC (hT i) i)
  have hBound {u : V ι→ℝ} (hu : ∀ w,|u w|≤B) : PolyGrowth u :=
    ⟨B,hB,0,fun w=>by simpa using hu w⟩
  have hDg : PolyGrowth (divergence T) := growth_finset_sum univ _ (fun i _ =>
    adjoint_growth (hBound (hT0 i)) (hBound (hT1 i i)))
  have hDI : Integrable (fun w => (divergence T w)^2) Γ := by
    rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
    simpa only [pow_two] using (hDg.mul hDg).integrable (hDC.mul hDC).measurable
  have hAI (i j : ι) : Integrable (fun w => (A i j w)^2) Γ := by
    rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
    simpa only [pow_two] using ((hBound (hA0 i j)).mul (hBound (hA0 i j))).integrable
      ((hA i j).mul (hA i j)).measurable
  have hAJ (i : ι) : Integrable (fun w => ∑ j, (A i j w)^2) Γ :=
    integrable_finsetSum _ (fun j _ => hAI i j)
  have hVI : Integrable v Γ := (integrable_finsetSum univ (fun i _ => hAJ i)).const_mul 2
  have hJI : Integrable J Γ := hDI.add hVI
  have hDr : Continuous (drift m k) := Continuous.neg <|
    continuous_finsetSum _ (fun j _ => (hk j).continuous.mul <|
      continuous_finsetSum _ (fun i _ => hAdjC (hm i j) i))
  have hmC : Continuous (fun p : V ι×V ι => mark m k p.1 p.2) := by
    unfold mark
    apply (hDr.comp continuous_fst).add
    refine continuous_finsetSum _ (fun i _ => ((EuclideanSpace.proj i).continuous.comp
      continuous_snd).mul ?_)
    simp_rw [row_eq]
    exact continuous_finsetSum _ (fun j _ => ((hA i j).comp continuous_fst).mul
      ((EuclideanSpace.proj j).continuous.comp continuous_snd))
  have hfC : Continuous f := hmC.pow 2
  have hDS : ∀ w, Integrable (fun g => f (w,g)) Γ := by
    intro w
    rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
    let D := mark m k w
    have hD : PolyGrowth D := by
      unfold D mark
      simp_rw [row_eq]
      exact (growth_const _).add (growth_finset_sum univ _ (fun i _ =>
        (growth_coord i).mul (growth_finset_sum univ _ (fun j _ =>
          (growth_const _).mul (growth_coord j)))))
    have hDC' : Continuous D := hmC.comp (continuous_const.prodMk continuous_id)
    change Integrable (fun g => D g^2) (gaussian ι)
    simpa only [pow_two] using (hD.mul hD).integrable (hDC'.mul hDC').measurable
  have hPt (w : V ι) : (∫ g, f (w,g) ∂Γ) ≤ J w :=
    mark_conditional_sobolev_bound m k (fun i j => (hm i j).differentiable (by norm_num))
      (fun j => (hk j).differentiable (by norm_num)) w
  have hPN (w : V ι) : 0 ≤ ∫ g, f (w,g) ∂Γ :=
    integral_nonneg (fun g => sq_nonneg (mark m k w g))
  have hNest : Integrable (fun w => ∫ g, f (w,g) ∂Γ) Γ := by
    apply hJI.mono' (hfC.measurable.aestronglyMeasurable.integral_prod_right')
    exact ae_of_all _ fun w => by rw [Real.norm_of_nonneg (hPN w)]; exact hPt w
  have hfI : Integrable f (Γ.prod Γ) := by
    apply (integrable_prod_iff hfC.measurable.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ hDS,?_⟩
    simp_rw [show ∀ p, ‖f p‖ = f p from fun p => Real.norm_of_nonneg (sq_nonneg _)]
    exact hNest
  refine ⟨hfI,?_⟩
  calc
    _ = ∫ w, ∫ g, f (w,g) ∂Γ ∂Γ := integral_prod _ hfI
    _ ≤ ∫ w, J w ∂Γ := integral_mono hNest hJI hPt
    _ = (∫ w, (divergence T w)^2 ∂Γ) +
          2*(∑ i,∑ j, ∫ w, (A i j w)^2 ∂Γ) := by
      unfold J v
      rw [integral_add hDI hVI,integral_const_mul,integral_finsetSum _ (fun i _ => hAJ i)]
      have h (i : ι) := integral_finsetSum (μ:=Γ) univ (fun j _ => hAI i j)
      simp_rw [h]
    _ ≤ _ := by
      refine add_le_add ?_ le_rfl
      simp_rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
      exact divergence_energy_le_bounded_first T hT hB hT0 (fun i j=>hT1 i j)

set_option maxHeartbeats 1800000 in
/-- Fully quantitative conditional-on-the-source-caps inequality. The
linearity of the actual clock needs both forward and adjoint op norms
of M, and the derivative of M is tested against k, not fully expanded. -/
theorem second_clock_from_coefficient_caps_bounded (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ)
    (hm : ∀ i j, ContDiff ℝ 2 (m i j)) (hk : ∀ j, ContDiff ℝ 2 (k j))
    (M K D E : ℝ)
    (hM : ∀ (w : V ι) (z : ι→ℝ), (∑ i, (∑ j, m i j w*z j)^2) ≤ M^2*(∑ j, (z j)^2))
    (hMt : ∀ (w : V ι) (z : ι→ℝ), (∑ j, (∑ i, m i j w*z i)^2) ≤ M^2*(∑ i, (z i)^2))
    (hK : ∀ w, (∑ j, (k j w)^2) ≤ K^2)
    (hD : ∀ w, (∑ j, ∑ i, (partialD i (k j) w)^2) ≤ D^2)
    (hE : ∀ w, (∑ i, ∑ l, (∑ j, partialD l (m i j) w*k j w)^2) ≤ E^2) :
    let Γ := stdGaussian (V ι)
    (∫ p : V ι×V ι, (mark m k p.1 p.2)^2 ∂(Γ.prod Γ)) ≤
      M^2*K^2 + 2*E^2 + 4*M^2*D^2 := by
  intro Γ
  let T := meanField m k
  let A := fun i j w => mixedCoeff m k w i j
  have hT0 (w : V ι) : (∑ i, (T i w)^2) ≤ M^2*K^2 := by
    simpa only [T,meanField,mul_comm] using
      (hM w (fun j => k j w)).trans (mul_le_mul_of_nonneg_left (hK w) (sq_nonneg M))
  have hT1 (i l : ι) (w : V ι) : partialD l (T i) w =
      (∑ j, m i j w * partialD l (k j) w) + ∑ j, partialD l (m i j) w * k j w := by
    unfold T meanField
    have h (j : ι) : DifferentiableAt ℝ (fun z => k j z*m i j z) w :=
      ((hk j).differentiable (by norm_num) w).mul ((hm i j).differentiable (by norm_num) w)
    have hF : partialD l (fun w => ∑ j, k j w*m i j w) w =
        ∑ j, partialD l (fun z => k j z*m i j z) w := by
      unfold partialD
      rw [fderiv_fun_sum (u:=univ) (A:=fun j z => k j z*m i j z) (fun j _ => h j),_root_.sum_apply]
    rw [hF,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [partial_mul ((hk j).differentiable (by norm_num) w) ((hm i j).differentiable (by norm_num) w)]
    ring
  have hT2 (w : V ι) : (∑ i, ∑ l, (partialD l (T i) w)^2) ≤ 2*(M^2*D^2) + 2*E^2 := by
    let p := fun i l => ∑ j, m i j w*partialD l (k j) w
    let q := fun i l => ∑ j, partialD l (m i j) w*k j w
    have hp : (∑ i, ∑ l, (p i l)^2) ≤ M^2*D^2 := by
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun i l => (p i l)^2)]
      calc
        _ ≤ ∑ l, M^2*(∑ j, (partialD l (k j) w)^2) := sum_le_sum (fun l _ => hM w _)
        _ ≤ _ := by
          rw [← mul_sum,sum_comm (s:=univ) (t:=univ) (f:=fun l j => (partialD l (k j) w)^2)]
          exact mul_le_mul_of_nonneg_left (hD w) (sq_nonneg M)
    have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun l _ =>
      show (partialD l (T i) w)^2 ≤ 2*(p i l)^2 + 2*(q i l)^2 from by
        rw [hT1]
        change (p i l+q i l)^2 ≤ _
        nlinarith [sq_nonneg (p i l-q i l)]))
    simp_rw [sum_add_distrib,← mul_sum] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
      (mul_le_mul_of_nonneg_left (hE w) (by norm_num)))
  have hA (w : V ι) : (∑ i, ∑ j, (A i j w)^2) ≤ M^2*D^2 := by
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun i j => (A i j w)^2)]
    calc
      _ ≤ ∑ j, M^2*(∑ i, (partialD i (k j) w)^2) := sum_le_sum (fun j _ => hMt w _)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hD w) (sq_nonneg M)
  have hTC (i : ι) : ContDiff ℝ 2 (T i) := ContDiff.sum (s:=univ) (fun j _ => (hk j).mul (hm i j))
  let B2 := M^2*K^2+(2*(M^2*D^2)+2*E^2)+M^2*D^2
  let B := Real.sqrt B2
  have hB2 : 0≤B2 := by unfold B2; positivity
  have hBn : 0≤B := Real.sqrt_nonneg _
  have hRead {x : ℝ} (hx : x^2≤B2) : |x|≤B := by
    apply (abs_le).2
    apply abs_le_of_sq_le_sq' _ hBn
    rwa [Real.sq_sqrt hB2]
  have hTTN (a : ι→ℝ) (i : ι) : (a i)^2≤∑ j,(a j)^2 :=
    single_le_sum (fun j _=>sq_nonneg (a j)) (mem_univ i)
  have hTT2 (a : ι→ι→ℝ) (i j : ι) : (a i j)^2≤∑ i,∑ j,(a i j)^2 :=
    (hTTN (a i) j).trans (single_le_sum (fun l _=>sum_nonneg (fun k _=>sq_nonneg (a l k))) (mem_univ i))
  have hT0' (i : ι) (w : V ι) : |T i w|≤B :=
    hRead ((hTTN (fun j=>T j w) i).trans ((hT0 w).trans (by
      dsimp [B2]; nlinarith [sq_nonneg (M*D),sq_nonneg E])))
  have hT1' (i j : ι) (w : V ι) : |partialD j (T i) w|≤B :=
    hRead ((hTT2 (fun i j=>partialD j (T i) w) i j).trans ((hT2 w).trans (by
      dsimp [B2]; nlinarith [sq_nonneg (M*K),sq_nonneg (M*D)])))
  have hA0' (i j : ι) (w : V ι) : |A i j w|≤B :=
    hRead ((hTT2 (fun i j=>A i j w) i j).trans ((hA w).trans (by
      dsimp [B2]; nlinarith [sq_nonneg (M*K),sq_nonneg (M*D),sq_nonneg E])))
  have hBound {f : V ι→ℝ} (h : ∀ w,|f w|≤B) : PolyGrowth f :=
    ⟨B,hBn,0,fun z=>by simpa using h z⟩
  have hSq {f : V ι→ℝ} (hf : Continuous f) (hg : PolyGrowth f) :
      Integrable (fun w => (f w)^2) Γ := by
    rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
    simpa only [pow_two] using (hg.mul hg).integrable (hf.mul hf).measurable
  have h0I (i : ι) := hSq (hTC i).continuous (hBound (hT0' i))
  have h1I (i j : ι) := hSq (partial_contDiff (k:=1) (hTC i) j).continuous (hBound (hT1' i j))
  have h2I (i j : ι) := hSq (f:=A i j)
    (continuous_finsetSum _ (fun l _ => (hm l i).continuous.mul
      (partial_contDiff (k:=1) (hk j) l).continuous)) (hBound (hA0' i j))
  have hCap {f : V ι→ℝ} (hf : Integrable f Γ) {c : ℝ} (hh : ∀ w, f w ≤ c) :
      (∫ w, f w ∂Γ) ≤ c := by
    let : IsProbabilityMeasure Γ := by change IsProbabilityMeasure (stdGaussian (V ι)); infer_instance
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono hf (integrable_const c) hh)
  have h00 : (∑ i, ∫ w, (T i w)^2 ∂Γ) ≤ M^2*K^2 := by
    rw [← integral_finsetSum univ (fun i _ => h0I i)]
    exact hCap (integrable_finsetSum univ (fun i _ => h0I i)) hT0
  have h11 : (∑ i, ∑ j, ∫ w, (partialD j (T i) w)^2 ∂Γ) ≤ 2*(M^2*D^2) + 2*E^2 := by
    have he (i : ι) := integral_finsetSum (μ:=Γ) univ (fun j _ => h1I i j)
    simp_rw [← he]
    rw [← integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => h1I i j))]
    exact hCap (integrable_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => h1I i j))) hT2
  have h22 : (∑ i, ∑ j, ∫ w, (A i j w)^2 ∂Γ) ≤ M^2*D^2 := by
    have he (i : ι) := integral_finsetSum (μ:=Γ) univ (fun j _ => h2I i j)
    simp_rw [← he]
    rw [← integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => h2I i j))]
    exact hCap (integrable_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => h2I i j))) hA
  have h := (second_clock_tested_energy_bounded m k hm hk hBn hT0' hT1' hA0').2
  dsimp only [T,A] at h00 h11 h22
  exact h.trans (by linarith)


end
end ColdStartV13.GainClockSecondBounded
