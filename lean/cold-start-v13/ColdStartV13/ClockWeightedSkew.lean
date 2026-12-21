import ColdStartV13.ClockWeightedDivergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Weighted skew stationarity in the actual row-adjoint convention.
The source polynomial tail estimates can provide the exact L² and L¹
premises below; no compact support or Gaussian reversibility is used. -/
namespace ColdStartV13.ClockWeightedSkew
open MeasureTheory Filter
open ColdStartV13.ClockWeightedDivergence
open scoped ContDiff
noncomputable section
variable {B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [MeasurableSpace B] [BorelSpace B] [Fintype ι]

def skewVelocity (b : Module.Basis ι ℝ B) (U : B→ℝ) (K : B→B→L[ℝ]B) (z : B) : B :=
  ∑ i, ((fderiv ℝ U z (b i)) • K z (b i) - (fderiv ℝ K z (b i)) (b i))

def flux (b : Module.Basis ι ℝ B) (K : B→B→L[ℝ]B) (φ : B→ℝ) (i : ι) (z : B) : ℝ :=
  fderiv ℝ φ z (K z (b i))

omit [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] [Fintype ι] in
theorem flux_derivative (b : Module.Basis ι ℝ B) {K : B→B→L[ℝ]B} {φ : B→ℝ}
    (hK : Differentiable ℝ K) (hφ : ContDiff ℝ 2 φ) (i : ι) (z : B) :
    fderiv ℝ (flux b K φ i) z (b i) =
      fderiv ℝ (fderiv ℝ φ) z (b i) (K z (b i)) +
        fderiv ℝ φ z ((fderiv ℝ K z (b i)) (b i)) := by
  let A := ContinuousLinearMap.apply ℝ B (b i)
  have hF := ((hφ.fderiv_right (m:=1) (by norm_num)).differentiable_one z).hasFDerivAt
  have hG := A.hasFDerivAt.comp z (hK z).hasFDerivAt
  have h := hF.clm_apply hG
  change HasFDerivAt (flux b K φ i) _ z at h
  rw [h.fderiv]
  exact add_comm _ _

omit [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B] in
theorem skew_hessian_zero (b : Module.Basis ι ℝ B) (K : B→L[ℝ]B)
    (hSk : ∀ i j, b.coord i (K (b j)) = - b.coord j (K (b i)))
    (H : B→L[ℝ]B→L[ℝ]ℝ) (hH : ∀ v w, H v w=H w v) :
    (∑ i, H (b i) (K (b i))) = 0 := by
  classical
  let c := fun (i j : ι) => b.coord i (K (b j))
  have he (i : ι) : H (b i) (K (b i)) = ∑ j, c j i*H (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr (K (b i)),map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul]; rfl
  simp_rw [he]
  have hn : (∑ i, ∑ j, c j i*H (b i) (b j)) = -(∑ i, ∑ j, c j i*H (b i) (b j)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change b.coord i (K (b j))*H (b j) (b i) = -(b.coord j (K (b i))*H (b i) (b j))
      rw [hSk i j,hH (b j) (b i)]
      ring
  linarith only [hn]

set_option maxHeartbeats 1100000 in
/-- A skew field defined by the weighted row adjoint makes zero
contribution to the expectation of a genuinely noncompact test. -/
theorem skew_stationary_gibbs (base : Measure B) [base.IsAddHaarMeasure]
    (b : Module.Basis ι ℝ B) (U : B→ℝ) (K : B→B→L[ℝ]B) (φ : B→ℝ)
    (hU : Differentiable ℝ U) (hK : Differentiable ℝ K) (hφ : ContDiff ℝ 2 φ)
    (hZ : Integrable (fun x => Real.exp (-U x)) base)
    (hSk : ∀ z i j, b.coord i (K z (b j)) = -b.coord j (K z (b i)))
    (hScore : MemLp (fderiv ℝ U) 2 (law base U))
    (hF : ∀ i, MemLp (flux b K φ i) 2 (law base U))
    (hFD : ∀ i, Integrable (fun z => fderiv ℝ (flux b K φ i) z (b i)) (law base U)) :
    Integrable (fun z => fderiv ℝ φ z (skewVelocity b U K z)) (law base U) ∧
    (∫ z, fderiv ℝ φ z (skewVelocity b U K z) ∂(law base U)) = 0 := by
  classical
  let q := fun i (z : B) => fderiv ℝ U z (b i)*flux b K φ i z
  let d := fun i (z : B) => fderiv ℝ (flux b K φ i) z (b i)
  have hs (i : ι) : MemLp (fun z => fderiv ℝ U z (b i)) 2 (law base U) :=
    (ContinuousLinearMap.apply ℝ ℝ (b i)).comp_memLp' hScore
  have hqi (i : ι) : Integrable (q i) (law base U) := (hs i).integrable_mul (hF i)
  have hf (i : ι) : Differentiable ℝ (flux b K φ i) :=
    ((hφ.fderiv_right (m:=1) (by norm_num)).differentiable (by norm_num)).clm_apply
      ((ContinuousLinearMap.apply ℝ B (b i)).differentiable.comp hK)
  have he (z : B) : fderiv ℝ φ z (skewVelocity b U K z) = ∑ i, (q i z-d i z) := by
    have hZ' := skew_hessian_zero b (K z) (hSk z) (fderiv ℝ (fderiv ℝ φ) z)
      (hφ.contDiffAt.isSymmSndFDerivAt (by norm_num))
    rw [skewVelocity,map_sum]
    simp only [map_sub,map_smul,smul_eq_mul,q,flux,d]
    simp_rw [flux_derivative b hK hφ]
    simp only [sub_add_eq_sub_sub,Finset.sum_sub_distrib]
    rw [hZ',sub_zero]
  have hii (i : ι) : Integrable (fun z => q i z-d i z) (law base U) := (hqi i).sub (hFD i)
  refine ⟨(integrable_finsetSum _ (fun i _ => hii i)).congr (Eventually.of_forall fun z => (he z).symm),?_⟩
  simp_rw [he]
  rw [integral_finsetSum (f:=fun i z => q i z-d i z) _ (fun i _ => hii i)]
  apply Finset.sum_eq_zero
  intro i _
  rw [integral_sub (hqi i) (hFD i)]
  exact sub_eq_zero.mpr (scalar_weighted_ibp base U (flux b K φ i) (b i) hU
    (hf i) hZ (hs i) (hF i) (hFD i)).symm

end
end ColdStartV13.ClockWeightedSkew
