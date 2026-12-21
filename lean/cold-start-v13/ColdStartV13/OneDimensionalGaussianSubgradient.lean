import ColdStartV13.PositiveQuantile
import ColdStartV13.PositiveDerivativeIBP
import ColdStartV13.ShiftedPosteriorTransport

/-! # The Gaussian entropy subgradient instantiated in dimension one
The actual monotone quantile transport witnesses the estimate for real-valued
posterior laws. No transport/Jacobian or diagonal moment is assumed. -/
namespace ColdStartV13.OneDimensionalGaussianSubgradient
open MeasureTheory InformationTheory ProbabilityTheory Set Filter InnerProductSpace
open ColdStartV13.GibbsCurvature ColdStartV13.ShiftedPosteriorEntropy
open ColdStartV13.EntropyJacobian ColdStartV13.EntropyChange
open ColdStartV13.PositiveQuantile ColdStartV13.PositiveDerivativeIBP
open ColdStartV13.TriangularEntropySubgradient ColdStartV13.ShiftedPosteriorTransport
open ColdStartV13.ShiftedPlane
open scoped ENNReal RealInnerProductSpace

noncomputable section

theorem normalizedDensity_integral_one {W : ℝ → ℝ}
    (hW : Continuous W) (hIW : Integrable (fun x => Real.exp (-W x)) volume) :
    ∫ x, normalizedDensity W x ∂volume = 1 := by
  unfold normalizedDensity
  rw [integral_div]
  exact div_self (partition_pos hW hIW).ne'

/-- A genuine smooth positive rearrangement of two real Gibbs laws. -/
theorem gibbs_transport_exists {U V : ℝ → ℝ} (hU : Continuous U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume) :
    ∃ T : ℝ ≃ᵐ ℝ, ∃ a : ℝ → ℝ, (gibbs U).map T = gibbs V ∧
      ContDiff ℝ 1 (T : ℝ → ℝ) ∧ (∀ x, 0 < a x) ∧ ∀ x, HasDerivAt T (a x) x := by
  let f := normalizedDensity U
  let g := normalizedDensity V
  have hfi : Integrable f volume := hIU.div_const _
  have hgi : Integrable g volume := hIV.div_const _
  have hfc : Continuous f := hU.neg.rexp.div_const _
  have hgc : Continuous g := hV.neg.rexp.div_const _
  have hfp := density_positive hU hIU
  have hgp := density_positive hV hIV
  have hfz := normalizedDensity_integral_one hU hIU
  have hgz := normalizedDensity_integral_one hV hIV
  let S := rearrange hfi hfc hfp hfz hgi hgc hgp hgz
  let T := S.toHomeomorph.toMeasurableEquiv
  let a := fun x => f x / g (S x)
  have hda (x : ℝ) : HasDerivAt (T : ℝ → ℝ) (a x) x :=
    rearrange_derivative hfi hfc hfp hfz hgi hgc hgp hgz x
  have hac : Continuous a := hfc.div (hgc.comp S.continuous) (fun x => (hgp _).ne')
  refine ⟨T,a,?_,?_,fun x => div_pos (hfp x) (hgp _),hda⟩
  · rw [gibbs_eq_withDensity U,gibbs_eq_withDensity V]
    exact rearrange_map hfi hfc hfp hfz hgi hgc hgp hgz
  · rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hda x).differentiableAt,?_⟩
    have hd : (fderiv ℝ (T : ℝ → ℝ)) = fun x => a x • ContinuousLinearMap.id ℝ ℝ := by
      funext x
      rw [(hda x).hasFDerivAt.fderiv]
      apply ContinuousLinearMap.ext
      intro y
      simp [mul_comm]
    rw [hd]
    exact hac.smul continuous_const

/-- AS entropy lower subgradient for the actual one-dimensional posterior
pair. The potential moments and score assumptions are analytic (finite
posterior moments); no monotone transport existence is required. -/
theorem shifted_posterior_subgradient_real
    {U V : ℝ → ℝ} (hU : Differentiable ℝ U) (hV : Continuous V)
    (hIU : Integrable (fun x => Real.exp (-U x)) volume)
    (hIV : Integrable (fun x => Real.exp (-V x)) volume)
    {v : ℝ} (hv : 0 < v) (z w : ℝ)
    (hUμ : Integrable (basePosterior U v z) (gibbs (basePosterior U v z)))
    (hVν : Integrable (shiftedPosterior V v z w) (gibbs (shiftedPosterior V v z w)))
    (hWμ : Integrable (quadratic v z) (gibbs (basePosterior U v z)))
    (hWν : Integrable (quadratic v z) (gibbs (shiftedPosterior V v z w)))
    (hX2 : MemLp (id : ℝ → ℝ) 2 (gibbs (basePosterior U v z)))
    (hY2 : MemLp (id : ℝ → ℝ) 2 (gibbs (shiftedPosterior V v z w)))
    (hScore : MemLp (deriv (basePosterior U v z)) 2 (gibbs (basePosterior U v z))) :
    ∃ T : ℝ ≃ᵐ ℝ, (gibbs (basePosterior U v z)).map T =
      gibbs (shiftedPosterior V v z w) ∧
      (∫ x, subgradientCost U v x (T x-x) ∂gibbs (basePosterior U v z)) ≤
        (klDiv (gibbs (shiftedPosterior V v z w)) (gibbs (quadratic v z))).toReal -
        (klDiv (gibbs (basePosterior U v z)) (gibbs (quadratic v z))).toReal := by
  let A := basePosterior U v z
  let B := shiftedPosterior V v z w
  let μ := gibbs A
  have hA : Differentiable ℝ A := fun x =>
    ((hU x).hasFDerivAt.add (quadratic_derivative v z x)).differentiableAt
  have hVw : Continuous (fun x => V (x+w)) := hV.comp (continuous_id.add continuous_const)
  have hB : Continuous B := hVw.add (quadratic_continuous v z)
  have hIA := basePosterior_integrable hU.continuous hIU hv z
  have hIB := basePosterior_integrable hVw (hIV.comp_add_right w) hv z
  let : IsProbabilityMeasure μ := gibbs_probability hIA
  obtain ⟨T,a,hMap,hTC,hp,hDa⟩ := gibbs_transport_exists hA.continuous hB hIA hIB
  let T' := fun x => a x • ContinuousLinearMap.id ℝ ℝ
  have hDF (x : ℝ) : HasFDerivAt T (T' x) x := by
    convert (hDa x).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro y
    simp [T',mul_comm]
  let b := stdOrthonormalBasis ℝ ℝ
  have hp' (x : ℝ) (i : Fin (Module.finrank ℝ ℝ)) : 0 < inner ℝ (b i) (T' x (b i)) := by
    change 0 < inner ℝ (b i) (a x * b i)
    rw [← smul_eq_mul,real_inner_smul_right,b.inner_eq_ite i i]
    simpa using hp x
  have hTri (x : ℝ) : (matrixOf b (T' x)).IsLowerTriangular := by
    intro i j hij
    have hi : i = j := by
      apply Fin.ext
      have a₁ : (i : ℕ) < 1 := lt_of_lt_of_eq i.prop (Module.finrank_self ℝ)
      have a₂ : (j : ℕ) < 1 := lt_of_lt_of_eq j.prop (Module.finrank_self ℝ)
      omega
    subst j
    exact (lt_irrefl i hij).elim
  have hT2 : MemLp (T : ℝ → ℝ) 2 μ := by
    have hM : MemLp (id : ℝ → ℝ) 2 (μ.map T) := hMap ▸ hY2
    exact hM.comp_of_map T.measurable.aemeasurable
  have hE : MemLp (fun x => T x-x) 2 μ := hT2.sub hX2
  have hScore' (i : Fin (Module.finrank ℝ ℝ)) :
      MemLp (fun x => fderiv ℝ A x (b i)) 2 μ := by
    have hEq : (fun x => fderiv ℝ A x (b i)) =
        fun x => (b i)*deriv A x := by
      funext x
      rw [(hA x).hasDerivAt.hasFDerivAt.fderiv]
      rfl
    rw [hEq]
    exact hScore.const_mul (b i)
  have hD (i : Fin (Module.finrank ℝ ℝ)) :
      Integrable (fun x => diagDisplacement b (T' x) i) μ := by
    let f := fun x => inner ℝ (b i) (T x)
    have hf : ContDiff ℝ 1 f := contDiff_const.inner ℝ hTC
    have hDfun (x : ℝ) : fderiv ℝ f x (b i) = inner ℝ (b i) (T' x (b i)) := by
      have h := ((innerSL ℝ (b i)).hasFDerivAt.comp x (hDF x)).fderiv
      change fderiv ℝ f x = (innerSL ℝ (b i)).comp (T' x) at h
      rw [h]
      rfl
    have h := directional_integrable_of_nonneg hA hIA hf (hScore' i) (hT2.const_inner (b i))
      (fun x => by rw [hDfun]; exact (hp' x i).le)
    have hEq : (fun x => diagDisplacement b (T' x) i) = fun x => fderiv ℝ f x (b i)-1 := by
      funext x
      simp only [diagDisplacement,hDfun]
    rw [hEq]
    exact h.sub (integrable_const 1)
  exact ⟨T,hMap,shifted_posterior_subgradient_of_triangular_map b hU hV hIU hIV hv z w
    hUμ hVν hWμ hWν T hDF hMap hTri hp' hScore' hE hD⟩

end
end ColdStartV13.OneDimensionalGaussianSubgradient
