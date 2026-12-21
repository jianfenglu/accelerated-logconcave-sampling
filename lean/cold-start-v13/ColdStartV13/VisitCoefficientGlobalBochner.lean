import ColdStartV13.VisitCoefficientProjectedBochner
import ColdStartV13.GibbsDensityLogSobolev
/-! §6.2. Remove the compact-support restriction on projected Bochner
without introducing a full-dimensional cost. Full finite Sobolev energy is
only used for cutoff domination: the bound retains exactly D_C F. -/
open MeasureTheory Filter Finset
open ColdStartV13.GaussianGibbsIBP
open ColdStartV13.GaussianSobolev (V partialD basisDir)
open ColdStartV13.WeightedRowBochner (divergence adjoint)
open ColdStartV13.VisitCoefficientProjectedBochner
open ColdStartV13.GibbsDensityLogSobolev
open AutoSamplingTheory.TechnicalLemmas.Analysis.Calculus.Cutoff
open private fatou_of_integral_bounds cutoff_pointwise_eventually cutoff_squared_energy_le from
  ColdStartV13.GibbsDensityLogSobolev
open private partial_contDiff partial_compact from ColdStartV13.GaussianSobolev
open private hcompact_sum from ColdStartV13.VisitCoefficientProjectedBochner
open scoped Topology ContDiff
namespace ColdStartV13.VisitCoefficientGlobalBochner
noncomputable section
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def dir (C : Matrix I J ℝ) (b : J) : V I := ∑ i, C i b • basisDir i

omit [Fintype J] in
theorem restricted_entry (f : J→V I→ℝ) (C : Matrix I J ℝ) (x : V I) (a b : J) :
    (jac f x*C) a b = fderiv ℝ (f a) x (dir C b) := by
  simp only [Matrix.mul_apply,dir,map_sum,map_smul,smul_eq_mul,jac,partialD]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

def cost (C : Matrix I J ℝ) (L c : ℝ) (f : J→V I→ℝ) (x : V I) : ℝ :=
  L*c^2*(∑ a, (f a x)^2) + ∑ a, ∑ b, ((jac f x*C) a b)^2

private theorem cost_cont (C : Matrix I J ℝ) (L c : ℝ) (f : J→V I→ℝ)
    (hf : ∀ a, ContDiff ℝ 2 (f a)) : Continuous (cost C L c f) := by
  unfold cost
  refine (continuous_const.mul (continuous_finsetSum _ (fun a _ => (hf a).continuous.pow 2))).add ?_
  refine continuous_finsetSum _ (fun a _ => continuous_finsetSum _ (fun b _ => ?_))
  simp_rw [restricted_entry]
  exact (((hf a).continuous_fderiv (by norm_num)).clm_apply continuous_const).pow 2

private theorem divergence_cont (W : V I→ℝ) (hW : ContDiff ℝ 2 W)
    (f : I→V I→ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) : Continuous (divergence W f) := by
  unfold divergence adjoint
  exact continuous_finsetSum _ (fun i _ => ((partial_contDiff (k:=1) hW i).continuous.mul
    (hf i).continuous).sub (partial_contDiff (k:=1) (hf i) i).continuous)

set_option maxHeartbeats 1200000 in
theorem global_projected_bochner (W : V I → ℝ) (hW : ContDiff ℝ 2 W)
    (hZ : Integrable (fun x => Real.exp (-W x)) (volume : Measure (V I)))
    (C : Matrix I J ℝ) (f : J→V I→ℝ) (hf : ∀ a, ContDiff ℝ 2 (f a))
    (hf2 : ∀ a, Integrable (fun x => (f a x)^2) (gibbs W))
    (hdf2 : ∀ a, Integrable (fun x => ‖fderiv ℝ (f a) x‖^2) (gibbs W))
    (L c : ℝ) (hL : 0 ≤ L)
    (hHess : ∀ x (v : I→ℝ), (∑ i, ∑ j, v i*(partialD i (partialD j W) x*v j))
      ≤ L * ∑ i, (v i)^2)
    (hC : ∀ v : J→ℝ, (∑ i, (∑ a, C i a * v a)^2) ≤ c^2 * ∑ a, (v a)^2) :
    Integrable (fun x => (divergence W (projected C f) x)^2) (gibbs W) ∧
    (∫ x, (divergence W (projected C f) x)^2 ∂gibbs W) ≤ ∫ x, cost C L c f x ∂gibbs W := by
  classical
  let μ := gibbs W
  let : IsProbabilityMeasure μ := isProbabilityMeasure_tilted hZ
  let χ (n : ℕ) := radialSmoothCutoff ((n:ℝ)+1) (E:=V I)
  let fn (n : ℕ) (a : J) (x : V I) := χ n x*f a x
  have hc (n : ℕ) (a : J) : ContDiff ℝ 2 (fn n a) :=
    ((radialSmoothCutoff_contDiff (E:=V I) (show 0<(n:ℝ)+1 by positivity)).of_le (by simp)).mul (hf a)
  have hs (n : ℕ) (a : J) : HasCompactSupport (fn n a) :=
    (radialSmoothCutoff_hasCompactSupport (show 0<(n:ℝ)+1 by positivity)).mul_right
  have hloc (x : V I) : ∀ᶠ n : ℕ in atTop, ∀ a : J, fn n a =ᶠ[𝓝 x] f a :=
    eventually_all.mpr (fun a => cutoff_pointwise_eventually (f a) x)
  obtain ⟨K,hK,hKb⟩ := radialSmoothCutoff_fderiv_bound (E:=V I)
  let B (a : J) (x : V I) := 2*‖fderiv ℝ (f a) x‖^2 + 2*K^2*(f a x)^2
  let bound (x : V I) := L*c^2*(∑ a, (f a x)^2) + ∑ a, ∑ b, B a x*‖dir C b‖^2
  have hiB (a : J) : Integrable (B a) μ := ((hdf2 a).const_mul 2).add ((hf2 a).const_mul _)
  have hib : Integrable bound μ := ((integrable_finsetSum _ (fun a _ => hf2 a)).const_mul _).add
    (integrable_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => (hiB a).mul_const _)))
  have hpay : Tendsto (fun n => ∫ x, cost C L c (fn n) x ∂μ) atTop
      (𝓝 (∫ x, cost C L c f x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence bound
      (fun n => (cost_cont C L c (fn n) (hc n)).aestronglyMeasurable) hib
    · intro n
      apply ae_of_all
      intro x
      have hχ := radialSmoothCutoff_mem_Icc ((n:ℝ)+1) x
      have hχ' : (χ n x)^2 ≤ 1 := by dsimp [χ]; nlinarith [hχ.1,hχ.2]
      rw [Real.norm_of_nonneg (show 0≤cost C L c (fn n) x by unfold cost; positivity)]
      apply add_le_add
      · refine mul_le_mul_of_nonneg_left (sum_le_sum (fun a _ => ?_)) (by positivity)
        exact (mul_pow _ _ _).trans_le (by simpa using mul_le_mul_of_nonneg_right hχ' (sq_nonneg (f a x)))
      · refine sum_le_sum (fun a _ => sum_le_sum (fun b _ => ?_))
        rw [restricted_entry]
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fn n a) x) (dir C b)
        have h2 := cutoff_squared_energy_le ((hf a).differentiable (by norm_num))
          (le_add_of_nonneg_left (Nat.cast_nonneg n)) hK.le (hKb _ (by positivity)) x
        calc
          _ = ‖fderiv ℝ (fn n a) x (dir C b)‖^2 := by rw [Real.norm_eq_abs,sq_abs]
          _ ≤ (‖fderiv ℝ (fn n a) x‖*‖dir C b‖)^2 := by gcongr
          _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    · apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hloc x] with n hn
      unfold cost
      simp_rw [restricted_entry]
      have hd (a : J) : fderiv ℝ (fn n a) x = fderiv ℝ (f a) x := (hn a).fderiv_eq
      simp only [hd, fun a => (hn a).self_of_nhds]
  let gn (n : ℕ) (x : V I) := (divergence W (projected C (fn n)) x)^2
  let g (x : V I) := (divergence W (projected C f) x)^2
  have hup (n : ℕ) (i : I) : ContDiff ℝ 2 (projected C (fn n) i) :=
    ContDiff.sum (fun a _ => contDiff_const.mul (hc n a))
  have hus (n : ℕ) (i : I) : HasCompactSupport (projected C (fn n) i) :=
    hcompact_sum _ (fun a => (hs n a).mul_left)
  have hgn (n : ℕ) : Continuous (gn n) := (divergence_cont W hW _ (hup n)).pow 2
  have hg : Continuous g := (divergence_cont W hW _ (fun i =>
    ContDiff.sum (fun a _ => contDiff_const.mul (hf a)))).pow 2
  have hgi (n : ℕ) : Integrable (gn n) μ := by
    apply (hgn n).integrable_of_hasCompactSupport
    have hdiv : HasCompactSupport (divergence W (projected C (fn n))) :=
      hcompact_sum _ (fun i => (hus n i).mul_left.sub (partial_compact (hus n i) i))
    have hh : HasCompactSupport (fun x => divergence W (projected C (fn n)) x *
        divergence W (projected C (fn n)) x) := hdiv.mul_right
    simpa only [gn,pow_two] using hh
  apply fatou_of_integral_bounds hg.measurable hgi (fun n => (hgn n).measurable)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) _ hpay
  · intro n
    exact projected_bochner W hW hZ C (fn n) (hc n) (hs n) L c hL hHess hC
  · intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hloc x] with n hn
    have hproj (i : I) : projected C (fn n) i =ᶠ[𝓝 x] projected C f i := by
      filter_upwards [eventually_all.mpr hn] with y hy
      simp only [projected,hy]
    unfold g gn divergence adjoint partialD
    have hd (i : I) : fderiv ℝ (projected C (fn n) i) x = fderiv ℝ (projected C f i) x :=
      (hproj i).fderiv_eq
    simp only [hd, fun i => (hproj i).self_of_nhds]

end
end ColdStartV13.VisitCoefficientGlobalBochner
#print axioms ColdStartV13.VisitCoefficientGlobalBochner.global_projected_bochner
