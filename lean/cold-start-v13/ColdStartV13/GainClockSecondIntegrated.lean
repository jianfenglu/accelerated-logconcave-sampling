import ColdStartV13.GainClockSecondEnergy

/-! Gaussian product integrability and the quantitative integrated
second-clock estimate from explicit regularity and coefficient caps. -/

open MeasureTheory ProbabilityTheory InnerProductSpace Finset
namespace ColdStartV13.GainClockSecondIntegrated
open ColdStartV13.GaussianSobolev ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.GainClockGaussianQuadratic ColdStartV13.GainClockSecondEnergy

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open private partial_contDiff adjoint_growth growth_finset_sum from ColdStartV13.GaussianSobolevGrowth

set_option maxHeartbeats 1300000 in
/-- A second-clock bound with no ambient dimension in its constants.
The remaining physical task is to bound the three displayed
coefficient energies by the corresponding split/HS estimates. -/
theorem second_clock_tested_energy (m : ι→ι→V ι→ℝ) (k : ι→V ι→ℝ)
    (hm : ∀ i j, ContDiff ℝ 2 (m i j)) (hk : ∀ j, ContDiff ℝ 2 (k j))
    (hTg : ∀ i, GrowthTwo (meanField m k i))
    (hAg : ∀ i j, PolyGrowth (fun w => mixedCoeff m k w i j)) :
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
  have hDg : PolyGrowth (divergence T) := growth_finset_sum univ _ (fun i _ =>
    adjoint_growth (hTg i).value ((hTg i).first i))
  have hDI : Integrable (fun w => (divergence T w)^2) Γ := by
    rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
    simpa only [pow_two] using (hDg.mul hDg).integrable (hDC.mul hDC).measurable
  have hAI (i j : ι) : Integrable (fun w => (A i j w)^2) Γ := by
    rw [show Γ = gaussian ι from gaussian_eq_stdGaussian.symm]
    simpa only [pow_two] using ((hAg i j).mul (hAg i j)).integrable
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
      exact GaussianSobolevGrowth.divergence_energy_le T hT hTg

end
end ColdStartV13.GainClockSecondIntegrated
