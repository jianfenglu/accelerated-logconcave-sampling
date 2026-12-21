import ColdStartV13.V0808SignedQGaussianRead
import ColdStartV13.VisitCoefficientSourceBochner
import ColdStartV13.VisitSparePhysical
import ColdStartV13.StandardAxiomAudit

/-! Only the original root block and actual normalized observed column are
read by the signed initial force and contraction. Their joint Gaussian law
and the finite-precision tilt depend on just the common root coefficient. -/
namespace ColdStartV13.V0808SignedQRootPairLaw
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning VisitSparePhysical VisitCoefficientSourceBochner
open VisitRetainedArrayBayes RetainedWarmLikelihood
open ComparisonPhysicalDraws VisitCoefficientReadJets
open private map_weighted_pullback from ColdStartV13.WarmArrayLikelihood
open scoped ENNReal
noncomputable section
variable {d m n : ℕ}
local notation "X" => Space d

def pairRead (j : Fin m) (β : ℝ) (e : Fin m → ℝ) (y : ArraySpace m d) : X × X :=
  (readBlock j y, normalizedRead β e y)

theorem pairRead_measurable (j : Fin m) (β : ℝ) (e : Fin m → ℝ) :
    Measurable (pairRead (d:=d) j β e) :=
  (readBlock (d:=d) j).continuous.measurable.prodMk (normalizedRead (d:=d) β e).continuous.measurable

theorem gaussian (j : Fin m) {β : ℝ} (hb : 0 < β) (e : Fin m → ℝ)
    (he : (∑ i, e i ^ 2) = β ^ 2) :
    let c := e j / β
    (stdGaussian (ArraySpace m d)).map (pairRead j β e) =
      (((stdGaussian X).map (fun y : X => Real.sqrt (1 - c^2) • y)).prod
        (stdGaussian X)).map (V0808SignedQGaussianRead.restore c) := by
  intro c
  let J : X →L[ℝ] ArraySpace m d := axis β e
  let K : X →L[ℝ] ArraySpace m d := lift (basis j)
  have hJ := axis_unit (d:=d) hb e he
  have hK := lift_isometry (d:=d) (basis j) (basis_unit j)
  have hCross : K.adjoint.comp J = c • ContinuousLinearMap.id ℝ X := by
    ext1 x
    ext i
    change (lift (basis j)).adjoint (lift (fun k => e k / β) x) i = c * x i
    rw [basis_adjoint, lift_apply]
  have hc : c^2 ≤ 1 := by
    change (e j / β)^2 ≤ 1
    rw [div_pow, div_le_one₀ (pow_pos hb 2), ← he]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (e i)) (Finset.mem_univ j)
  have hRead : (fun y : ArraySpace m d => (K.adjoint y, J.adjoint y)) = pairRead j β e := by
    funext y
    change (K.adjoint y, J.adjoint y) = (readBlock j y, normalizedRead β e y)
    have hKread : K.adjoint y = readBlock j y := by
      ext i
      change (lift (basis j)).adjoint y i = y (j,i)
      exact basis_adjoint j y i
    rw [hKread, show J.adjoint = normalizedRead β e from axis_read β e]
  rw [← hRead]
  exact V0808SignedQGaussianRead.actual J K hJ hK hCross hc

/-- The exact same conditional momentum prior and finite precision β.
The result permits different padded arrays, not just equal all-ones and
root-only columns; it only identifies their two physical reads. -/
theorem retained (μ : Measure X) [IsProbabilityMeasure μ] (j : Fin m) (k : Fin n)
    {β : ℝ} (hb : 0 < β) (hβ : β^2 < 1) (e : Fin m → ℝ) (f : Fin n → ℝ)
    (he : (∑ i, e i ^ 2) = β^2) (hf : (∑ i, f i ^ 2) = β^2) (hroot : e j = f k) :
    ((sourceRetainedJoint μ (axis β e) β).fst).map (pairRead j β e) =
      ((sourceRetainedJoint μ (axis β f) β).fst).map (pairRead k β f) := by
  let W : X × X → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (ell μ β z.2))
  have hW : Measurable W :=
    ((Real.continuous_exp.comp (ell_contDiff μ hβ).continuous).measurable.comp measurable_snd).ennreal_ofReal
  rw [law_density μ hb hβ e he, law_density μ hb hβ f hf]
  change ((stdGaussian (ArraySpace m d)).withDensity (W ∘ pairRead j β e)).map (pairRead j β e) =
    ((stdGaussian (ArraySpace n d)).withDensity (W ∘ pairRead k β f)).map (pairRead k β f)
  rw [map_weighted_pullback _ (pairRead_measurable j β e) hW,
    map_weighted_pullback _ (pairRead_measurable k β f) hW,
    gaussian (d:=d) j hb e he, gaussian (d:=d) k hb f hf, hroot]

end
end ColdStartV13.V0808SignedQRootPairLaw
#assert_standard_axioms ColdStartV13.V0808SignedQRootPairLaw.gaussian
#assert_standard_axioms ColdStartV13.V0808SignedQRootPairLaw.retained
#print axioms ColdStartV13.V0808SignedQRootPairLaw.retained
