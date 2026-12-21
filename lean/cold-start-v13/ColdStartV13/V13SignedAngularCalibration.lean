import ColdStartV13.V13SignedAngularSkewRule
import ColdStartV13.GainVariationAlgebra

/-! Exact horizontal-intercept cancellation in the signed gain correction.
The external derivative of a family of gain paths is not its path-time
velocity, so these derivatives are represented separately. -/

open Set Filter
open scoped Topology

namespace ColdStartV13.SignedAngularCalibration

noncomputable section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Relative seed correction at an ordered gain prefix; the term
`r h Q` removes the endpoint's genuine physical gain velocity. -/
def correction (r : ℝ) (J : ℝ → W →L[ℝ] W) (A : ℝ → W)
    (h : ℝ → E →L[ℝ] W) (Q : ℝ → E) (u : ℝ) : W :=
  J u (A u + r • h u (Q u))

theorem correction_hasDerivWithinAt
    {I : Set ℝ} {u r : ℝ} (J : ℝ → W →L[ℝ] W)
    (A : ℝ → W) (h : ℝ → E →L[ℝ] W) (Q : ℝ → E)
    (B : W →L[ℝ] E) (G H : E →L[ℝ] W) (q p : E)
    (hJ : HasDerivWithinAt J (r • ((J u).comp (G.comp B)).comp (J u)) I u)
    (hA : HasDerivWithinAt A (-r • (H (Q u) + G p)) I u)
    (hh : HasDerivWithinAt h H I u) (hQ : HasDerivWithinAt Q q I u) :
    HasDerivWithinAt (correction r J A h Q)
      (r • J u (h u q - G (p - B (correction r J A h Q u)))) I u := by
  have hd := hJ.clm_apply (hA.add ((hh.clm_apply hQ).const_smul r))
  apply hd.congr_deriv
  simp only [correction, ContinuousLinearMap.comp_apply, smul_apply, map_add, map_sub,
    map_smul, neg_smul, map_neg, Pi.add_apply, Pi.smul_apply]
  module

/-- The relative velocity cancels the moving-angle contribution
`(∂θ dot g)Q` exactly, also at a vanishing leg or signed angle. -/
theorem correction_from_calibrated_force
    {I : Set ℝ} {u r : ℝ} (J : ℝ → W →L[ℝ] W)
    (A : ℝ → W) (h : ℝ → E →L[ℝ] W) (Q : ℝ → E)
    (B : W →L[ℝ] E) (G H : E →L[ℝ] W) (q p Qdot : E)
    (hJ : HasDerivWithinAt J (r • ((J u).comp (G.comp B)).comp (J u)) I u)
    (hA : HasDerivWithinAt A
      (-r • (H (Q u) + G (p+B (correction r J A h Q u)))) I u)
    (hh : HasDerivWithinAt h H I u) (hQ : HasDerivWithinAt Q q I u)
    (hq : q = r • Qdot) :
    HasDerivWithinAt (correction r J A h Q)
      (r^2 • J u (h u Qdot - G (r⁻¹ • p))) I u := by
  by_cases hr : r = 0
  · subst r
    convert correction_hasDerivWithinAt J A h Q B G H q
      (p + B (correction 0 J A h Q u)) hJ hA hh hQ using 1
    simp
  have hd := correction_hasDerivWithinAt J A h Q B G H q
    (p + B (correction r J A h Q u)) hJ hA hh hQ
  apply hd.congr_deriv
  simp only [add_sub_cancel_right,hq,map_smul,map_sub]
  have h1 : r*r*r⁻¹=r := by field_simp
  simp only [smul_sub,smul_smul,pow_two,h1]

end
end ColdStartV13.SignedAngularCalibration
#print axioms ColdStartV13.SignedAngularCalibration.correction_hasDerivWithinAt
#print axioms ColdStartV13.SignedAngularCalibration.correction_from_calibrated_force
