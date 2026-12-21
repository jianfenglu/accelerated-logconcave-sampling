import ColdStartV13.RelativeDeBruijn
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
namespace ColdStartV13.VisitNativeDensityIBP
open MeasureTheory Filter Set
open scoped ENNReal BigOperators
open ColdStartV13.RelativeDeBruijn
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (m : Measure E) [m.IsAddHaarMeasure]
set_option maxHeartbeats 500000

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [m.IsAddHaarMeasure] in
theorem density_integrable (p f : E→ℝ) (hp : Measurable p) (hpos : ∀ x, 0 ≤ p x) :
    Integrable f (densityLaw m p) ↔ Integrable (fun x => p x * f x) m := by
  unfold densityLaw
  rw [integrable_withDensity_iff hp.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hpos _),mul_comm]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [m.IsAddHaarMeasure] in
theorem integral_density (p f : E→ℝ) (hp : Measurable p) (hpos : ∀ x, 0 ≤ p x) :
    (∫ x, f x ∂(densityLaw m p)) = ∫ x, p x*f x ∂m := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]

/-- Exact integration by parts on the transported array density itself,
without a fictitious normalization, a compact-support premise, or replacing
the non-Hilbert sup product coordinates by unrelated Euclidean ones. -/
theorem density_coordinate_ibp (p φ N : E→ℝ) (v : E)
    (hpos : ∀ x, 0 < p x) (hp : Differentiable ℝ p) (hφ : Differentiable ℝ φ) (hN : Differentiable ℝ N)
    (hs : Integrable (fun x => fderiv ℝ (Real.log ∘ p) x v * (φ x*N x)) (densityLaw m p))
    (hφN : Integrable (fun x => φ x*N x) (densityLaw m p))
    (hDφ : Integrable (fun x => fderiv ℝ φ x v*N x) (densityLaw m p))
    (hDN : Integrable (fun x => φ x*fderiv ℝ N x v) (densityLaw m p)) :
    (∫ x, φ x * (-fderiv ℝ (Real.log ∘ p) x v * N x - fderiv ℝ N x v) ∂(densityLaw m p)) =
      ∫ x, fderiv ℝ φ x v*N x ∂(densityLaw m p) := by
  let g := fun x => φ x * N x
  let μ := densityLaw m p
  have hlog (x : E) : fderiv ℝ (Real.log ∘ p) x v = (p x)⁻¹ * fderiv ℝ p x v := by
    change fderiv ℝ (fun z => Real.log (p z)) x v = _
    rw [((hp x).hasFDerivAt.log (hpos x).ne').fderiv]
    rfl
  have he (x : E) : p x*(fderiv ℝ (Real.log ∘ p) x v*(φ x*N x)) = fderiv ℝ p x v*g x := by
    rw [hlog]
    dsimp [g]
    field_simp [(hpos x).ne']
  have hG (x : E) : fderiv ℝ g x v = fderiv ℝ φ x v*N x+φ x*fderiv ℝ N x v := by
    change fderiv ℝ (φ*N) x v = _
    rw [((hφ x).hasFDerivAt.mul (hN x).hasFDerivAt).fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul]
    ring
  have hPg : Integrable (fun x => fderiv ℝ p x v*g x) m :=
    ((density_integrable m _ _ hp.continuous.measurable (fun x => (hpos x).le)).mp hs).congr (ae_of_all _ he)
  have hDg : Integrable (fun x => fderiv ℝ g x v) μ :=
    (hDφ.add hDN).congr (ae_of_all _ (fun x => (hG x).symm))
  have hx := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hPg
    ((density_integrable m _ _ hp.continuous.measurable (fun x => (hpos x).le)).mp hDg)
    ((density_integrable m _ _ hp.continuous.measurable (fun x => (hpos x).le)).mp hφN)
    (fun x _ => hp x) (fun x _ => (hφ x).mul (hN x))
  have he' : (∫ x, fderiv ℝ g x v ∂μ) = -(∫ x, fderiv ℝ (Real.log ∘ p) x v*(φ x*N x) ∂μ) := by
    rw [show μ = densityLaw m p from rfl,integral_density m _ _ hp.continuous.measurable (fun x => (hpos x).le),
      integral_density m _ _ hp.continuous.measurable (fun x => (hpos x).le),hx]
    exact congrArg Neg.neg (integral_congr_ae (ae_of_all _ (fun x => (he x).symm)))
  simp_rw [hG] at he'
  rw [integral_add hDφ hDN] at he'
  calc
    _ = ∫ x, -(fderiv ℝ (Real.log ∘ p) x v * (φ x*N x)) - φ x*fderiv ℝ N x v ∂μ :=
      integral_congr_ae (ae_of_all _ (fun x => by ring))
    _ = -(∫ x, fderiv ℝ (Real.log ∘ p) x v*(φ x*N x) ∂μ) - ∫ x, φ x*fderiv ℝ N x v ∂μ := by
      have ht : Integrable (fun x => -(fderiv ℝ (Real.log ∘ p) x v * (φ x*N x))) μ := hs.neg
      have ht' : Integrable (fun x => φ x*fderiv ℝ N x v) μ := hDN
      rw [integral_sub ht ht',integral_neg]
    _ = _ := by linarith

end
end ColdStartV13.VisitNativeDensityIBP
#print axioms ColdStartV13.VisitNativeDensityIBP.density_coordinate_ibp
