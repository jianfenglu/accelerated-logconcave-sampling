import ColdStartV13.EntropyChange
import ColdStartV13.GaussianGibbsIBP

/-! # Entropy subgradient via a positive triangular rearrangement

This proves the entropy subgradient bound once provided a smooth lower
triangular transport between the actual laws; it does not assume optimality.
The diagonal integrability and transport existence are explicit. -/
namespace ColdStartV13.TriangularEntropySubgradient

open MeasureTheory InformationTheory ProbabilityTheory Function Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.EntropyJacobian ColdStartV13.EntropyChange
open scoped ENNReal RealInnerProductSpace

noncomputable section

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] [LinearOrder ι]

def diagDisplacement (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (i : ι) :=
  inner ℝ (b i) (A (b i))-1

theorem diagonal_ibp
    (b : OrthonormalBasis ι ℝ E) (T : E ≃ᵐ E) {T' : E → E →L[ℝ] E}
    (hDiff : ∀ x, HasFDerivAt T (T' x) x) {U : E → ℝ}
    (hU : Differentiable ℝ U)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hScore : ∀ i, MemLp (fun x => fderiv ℝ U x (b i)) 2 (gibbs U))
    (hE : MemLp (fun x => T x-x) 2 (gibbs U))
    (hD : ∀ i, Integrable (fun x => diagDisplacement b (T' x) i) (gibbs U))
    (i : ι) :
    (∫ x, diagDisplacement b (T' x) i ∂gibbs U) =
      ∫ x, fderiv ℝ U x (b i) * inner ℝ (b i) (T x-x) ∂gibbs U := by
  let l : E →L[ℝ] ℝ := innerSL ℝ (b i)
  let f : E → ℝ := fun x => inner ℝ (b i) (T x-x)
  have hf (x : E) := l.hasFDerivAt.comp x ((hDiff x).sub (hasFDerivAt_id x))
  have hh (x : E) : HasFDerivAt f (l.comp (T' x-ContinuousLinearMap.id ℝ E)) x := hf x
  have hd : (fun x => fderiv ℝ f x (b i)) = fun x => diagDisplacement b (T' x) i := by
    funext x
    rw [(hh x).fderiv]
    change inner ℝ (b i) (T' x (b i)-b i) = _
    unfold diagDisplacement
    rw [inner_sub_right,b.inner_eq_ite i i]
    simp
  have hg2 : MemLp f 2 (gibbs U) := hE.const_inner (b i)
  have h := GaussianGibbsIBP.integral_fderiv_eq_integral_score_mul U f (b i) hU
    (fun x => (hh x).differentiableAt) hIU (hScore i) hg2 (hd ▸ hD i)
  rw [hd] at h
  exact h

theorem triangular_entropy_subgradient
    (b : OrthonormalBasis ι ℝ E)
    {U V W : E → ℝ} (hU : Differentiable ℝ U) (hV : Continuous V)
    (hW : Continuous W)
    (hIU : Integrable (fun x => Real.exp (-U x)) (volume : Measure E))
    (hIV : Integrable (fun x => Real.exp (-V x)) (volume : Measure E))
    (hIW : Integrable (fun x => Real.exp (-W x)) (volume : Measure E))
    (hUμ : Integrable U (gibbs U)) (hVν : Integrable V (gibbs V))
    (hWμ : Integrable W (gibbs U)) (hWν : Integrable W (gibbs V))
    (T : E ≃ᵐ E) {T' : E → E →L[ℝ] E}
    (hDiff : ∀ x, HasFDerivAt T (T' x) x)
    (hmap : (gibbs U).map T = gibbs V)
    (hTri : ∀ x, (matrixOf b (T' x)).IsLowerTriangular)
    (hPos : ∀ x i, 0 < inner ℝ (b i) (T' x (b i)))
    (hScore : ∀ i, MemLp (fun x => fderiv ℝ U x (b i)) 2 (gibbs U))
    (hE : MemLp (fun x => T x-x) 2 (gibbs U))
    (hD : ∀ i, Integrable (fun x => diagDisplacement b (T' x) i) (gibbs U)) :
    (∫ x, W (T x)-W x-fderiv ℝ U x (T x-x) ∂gibbs U) ≤
      (klDiv (gibbs V) (gibbs W)).toReal - (klDiv (gibbs U) (gibbs W)).toReal := by
  let μ := gibbs U
  have hW₁ : Integrable (fun x => W (T x)) μ :=
    (show Integrable W (μ.map T) by rwa [hmap]).comp_measurable T.measurable
  obtain ⟨hLog,hKL⟩ := gibbs_entropy_change hU.continuous hV hW hIU hIV hIW
    hUμ hVν hWμ hWν T hDiff hmap
  have hdi : Integrable (fun x => ∑ i, diagDisplacement b (T' x) i) μ :=
    integrable_finsetSum _ (fun i _ => hD i)
  have hi (i : ι) : Integrable
      (fun x => fderiv ℝ U x (b i)*inner ℝ (b i) (T x-x)) μ :=
    (hScore i).integrable_mul (hE.const_inner (b i))
  have hS : (fun x => ∑ i, fderiv ℝ U x (b i)*inner ℝ (b i) (T x-x)) =
      (fun x => fderiv ℝ U x (T x-x)) := by
    funext x
    conv_rhs => rw [← b.sum_repr' (T x-x)]
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,mul_comm]
  have hI : Integrable (fun x => fderiv ℝ U x (T x-x)) μ := by
    rw [← hS]
    exact integrable_finsetSum _ (fun i _ => hi i)
  have hdE : (∫ x, ∑ i, diagDisplacement b (T' x) i ∂μ) =
      ∫ x, fderiv ℝ U x (T x-x) ∂μ := by
    rw [← hS,integral_finsetSum _ (fun i _ => hD i),integral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_congr rfl fun i _ => diagonal_ibp b T hDiff hU hIU hScore hE hD i
  have hbound := integral_mono_ae hLog hdi
    (Filter.Eventually.of_forall fun x => logdet_le_diagonal b _ (hTri x) (hPos x))
  change (∫ x, Real.log |(T' x).det| ∂μ) ≤ _ at hbound
  rw [hdE] at hbound
  have hWdiff : Integrable (fun x => W (T x)-W x) (gibbs U) := hW₁.sub hWμ
  change Integrable (fun x => fderiv ℝ U x (T x-x)) (gibbs U) at hI
  rw [hKL,integral_sub hWdiff hI,integral_sub hWdiff hLog]
  change (∫ x, Real.log |(T' x).det| ∂gibbs U) ≤ _ at hbound
  linarith only [hbound]

end
end ColdStartV13.TriangularEntropySubgradient
