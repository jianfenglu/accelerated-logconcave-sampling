import ColdStartV13.GaussianSobolev
import ColdStartV13.VisitMatrixPositionCutoff
import ColdStartV13.WeakGibbsLogSobolev

/-! Close the true Gaussian divergence on finite first Sobolev energy.
No pointwise polynomial growth or global integrability of the
divergence is assumed. -/
open Set Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology
open ColdStartV13.GaussianSobolev ColdStartV13.VisitMatrixPositionCutoff
open private ColdStartV13.WeakGibbsLogSobolev.fatou_ae from ColdStartV13.WeakGibbsLogSobolev
open private ColdStartV13.GaussianSobolev.partial_contDiff ColdStartV13.GaussianSobolev.adjoint_contDiff
  ColdStartV13.GaussianSobolev.adjoint_compact from ColdStartV13.GaussianSobolev
namespace ColdStartV13.SignedAngularClosedBochner
noncomputable section
variable {ι:Type} [Fintype ι] [DecidableEq ι]
local notation "E" => V ι

theorem genuine_energy (U : ι→E→ℝ) (hC:∀i,ContDiff ℝ 2 (U i))
    (h₀:∀i,Integrable (fun z=>U i z ^2) (gaussian ι))
    (h₁:∀i j,Integrable (fun z=>(partialD j (U i) z)^2) (gaussian ι)) :
    Integrable (fun z=>(divergence U z)^2) (gaussian ι) ∧
      (∫z,(divergence U z)^2 ∂gaussian ι)≤
        ∑i,(∫z,U i z ^2 ∂gaussian ι) + ∑i,∑j,(∫z,(partialD j (U i) z)^2 ∂gaussian ι) := by
  classical
  let μ:=gaussian ι
  let G:=fun (n:ℕ) (i:ι) (x:E)=>cutoff n x*U i x
  have hc(n:ℕ):ContDiff ℝ 2 (cutoff n:E→ℝ):=(cutoff_contDiff n).of_le (by norm_num)
  have hG(n:ℕ)(i:ι):ContDiff ℝ 2 (G n i):=(hc n).mul (hC i)
  have hGS(n:ℕ)(i:ι):HasCompactSupport (G n i):=(cutoff_compact n).mul_right
  have hev(x:E):∀ᶠ n:ℕ in atTop,∀i,G n i=ᶠ[𝓝 x] U i:=
    (cutoff_eventually_local_one x).mono fun n h i=>h.mono fun w hw=>by simp [G,hw]
  have hA(n:ℕ)(i:ι):ContDiff ℝ 1 (adjoint i (G n i)):=
    ColdStartV13.GaussianSobolev.adjoint_contDiff (k:=1) (hG n i) i
  have hCC(n:ℕ):Continuous (divergence (G n)):=continuous_finsetSum _ (fun i _=>(hA n i).continuous)
  have hCS(n:ℕ):HasCompactSupport (divergence (G n)):=by
    suffices ∀s:Finset ι, HasCompactSupport (∑i ∈ s, adjoint i (G n i)) by
      have heq : divergence (G n) = ∑i,adjoint i (G n i) := funext fun x => (Finset.sum_apply x univ _).symm
      rw [heq]
      exact this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [sum_empty] using (HasCompactSupport.zero : HasCompactSupport (0:E→ℝ))
    | insert a s ha ih => rw [sum_insert ha]; exact (ColdStartV13.GaussianSobolev.adjoint_compact (hGS n a) a).add ih
  have hI(n:ℕ):Integrable (fun z=>(divergence (G n) z)^2) μ:=
    ((hCC n).pow 2).integrable_of_hasCompactSupport (by simpa only [pow_two] using (hCS n).mul_right (f':=divergence (G n)))
  have hD :Continuous (divergence U):=continuous_finsetSum _ (fun i _=>
    (ColdStartV13.GaussianSobolev.adjoint_contDiff (k:=1) (hC i) i).continuous)
  have hconv(x:E):Tendsto (fun n=>(divergence (G n) x)^2) atTop (𝓝 ((divergence U x)^2)):=by
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [hev x] with n hn
    congr 1
    unfold divergence
    apply sum_congr rfl
    intro i _
    simp only [adjoint,partialD,(hn i).eq_of_nhds,(hn i).fderiv_eq]
  have hT₀(i:ι):Tendsto (fun n=>∫x,(G n i x)^2 ∂μ) atTop (𝓝 (∫x,(U i x)^2 ∂μ)):=by
    apply tendsto_integral_of_dominated_convergence (fun x=>(U i x)^2)
      (fun n=>((hG n i).continuous.pow 2).stronglyMeasurable.aestronglyMeasurable) (h₀ i)
    · intro n
      filter_upwards with x
      simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have hw:=cutoff_range n x
      change (cutoff n x*U i x)^2≤_
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hw.1 hw.2)
    · exact ae_of_all _ fun x=>tendsto_nhds_of_eventually_eq ((hev x).mono fun n hn=>by simp only [Pi.pow_apply,(hn i).eq_of_nhds])
  obtain ⟨C,hCp,hCG⟩:=cutoff_uniform_gradient («E»:=V ι)
  have hT₁(i j:ι):Tendsto (fun n=>∫x,(partialD j (G n i) x)^2 ∂μ) atTop (𝓝 (∫x,(partialD j (U i) x)^2 ∂μ)):=by
    let D:=fun x:E=>2*((partialD j (U i) x)^2+C^2*(U i x)^2)
    apply tendsto_integral_of_dominated_convergence D (fun n=>
      ((ColdStartV13.GaussianSobolev.partial_contDiff (k:=1) (hG n i) j).continuous.pow 2).stronglyMeasurable.aestronglyMeasurable)
      (((h₁ i j).add ((h₀ i).const_mul (C^2))).const_mul 2)
    · intro n
      filter_upwards with x
      simp only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
      have hform : partialD j (G n i) x= cutoff n x*partialD j (U i) x+U i x*partialD j (cutoff n) x:=by
        have h:=((hc n).differentiable (by norm_num) x).hasFDerivAt.mul ((hC i).differentiable (by norm_num) x).hasFDerivAt
        unfold partialD
        change fderiv ℝ ((cutoff n)*(U i)) x _ = _
        rw [h.fderiv]
        simp only [add_apply,smul_apply,smul_eq_mul]
      have hb:|partialD j (cutoff n) x|≤C:=by
        have he:‖basisDir j‖=1:=by simp [basisDir]
        simpa only [partialD,he,mul_one,Real.norm_eq_abs] using ((fderiv ℝ (cutoff n) x).le_opNorm (basisDir j)).trans (by rw [he,mul_one];exact hCG n x)
      have hcut: (cutoff n x)^2≤1:=pow_le_one₀ (cutoff_range n x).1 (cutoff_range n x).2
      have hpart:(partialD j (cutoff n) x)^2≤C^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [hform]
      dsimp only [D]
      nlinarith [sq_nonneg (cutoff n x*partialD j (U i) x-U i x*partialD j (cutoff n) x),
        mul_le_mul_of_nonneg_right hcut (sq_nonneg (partialD j (U i) x)),
        mul_le_mul_of_nonneg_right hpart (sq_nonneg (U i x))]
    · exact ae_of_all _ fun x=>tendsto_nhds_of_eventually_eq ((hev x).mono fun n hn=>by simp only [Pi.pow_apply,partialD,(hn i).fderiv_eq])
  have hT := (tendsto_finsetSum univ (fun i _=>hT₀ i)).add
    (tendsto_finsetSum univ (fun i _=>tendsto_finsetSum univ (fun j _=>hT₁ i j)))
  exact ColdStartV13.WeakGibbsLogSobolev.fatou_ae (hD.pow 2).stronglyMeasurable.aestronglyMeasurable hI
    (fun n=>(hCC n).measurable.pow_const 2) (fun _=>sq_nonneg _) (fun _ _=>sq_nonneg _)
    (ae_of_all _ hconv) hT (fun n=>divergence_energy_le (G n) (hG n) (hGS n))
end
end ColdStartV13.SignedAngularClosedBochner
#print axioms ColdStartV13.SignedAngularClosedBochner.genuine_energy

