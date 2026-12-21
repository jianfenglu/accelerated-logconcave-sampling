import ColdStartV13.VisitImpulseLocalInstantaneous

namespace ColdStartV13.VisitImpulseLocalCompactDerivative
open Set MeasureTheory ContinuousLinearMap Finset
open ColdStartV13.ComparisonTableTree ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitGrid
open ColdStartV13.LocalZeroGainRN ColdStartV13.VisitImpulsePhysicalFibreDefect
open ColdStartV13.VisitImpulsePhi0Frozen ColdStartV13.VisitImpulseNativeClockEnvelope
open ColdStartV13.VisitImpulseLocalClockWeights
open scoped NNReal
noncomputable section
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {p : ℕ} {q L r : ℝ}
local notation "B" => X×X
local notation "I" => Bool×Cube p

def velocity (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1) (t : ℝ) (z : X×B) : B :=
  ∑ i : I,rates p q L r t i • injections F hr hr₁ i z.1 z.2

def jacRate (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1) (t : ℝ) (z : X×B) : B→L[ℝ]B :=
  ∑ i : I,rates p q L r t i • fderiv ℝ (injections F hr hr₁ i z.1) z.2

theorem array_log (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1)
    (hF : ∀ s : ℝ,0<s→s≤1→ContDiff ℝ 1 (F.force s)) (z : X×B) :
    (fun u=>defect F hr hr₁ u z)=
      fun t=>Real.log (referenceDensity z.2)-Real.log (referenceDensity (phi0 F hr hr₁ t z))-
        Real.log (fderiv ℝ (fun y=>phi0 F hr hr₁ t (z.1,y)) z.2).det := by
  funext t
  have hθ : Differentiable ℝ (phi0 F hr hr₁ t) :=
    (contDiff_snd.sub (correction_contDiff F hr hr₁ t hF one_ne_zero)).differentiable one_ne_zero
  exact congrArg (fun A : B→L[ℝ]B=>Real.log (referenceDensity z.2)-
    Real.log (referenceDensity (phi0 F hr hr₁ t z))-Real.log A.det)
    (jac_slice F hr hr₁ t hθ z.1 z.2)

/-- The physical clock derivative, keeping the exact inverse and
the spatial Jacobian derivative of the same Φ⁰ chart. -/
theorem rate (F : Frame p q L X) (hr : 0<r) (hr₁ : r≤1) {k : ℝ≥0} (hk : k<1)
    (t : ℝ) (hLip : LipschitzWith k (correction F hr hr₁ t))
    (hF : ∀ s : ℝ,0<s→s≤1→ContDiff ℝ 2 (F.force s)) (z : X×B) :
    ∃ A : B≃L[ℝ]B, ‖A.symm.toContinuousLinearMap‖≤(1-(k:ℝ))⁻¹ ∧
      HasDerivAt (fun u=>defect F hr hr₁ u z)
        (ColdStartV13.LocalZeroGainLag.referenceCovector (phi0 F hr hr₁ t z) (velocity F hr hr₁ t z)-
          LinearMap.trace ℝ B (A.symm.toContinuousLinearMap.comp (jacRate F hr hr₁ t z)).toLinearMap) t := by
  have hF₁ (s : ℝ) (hs : 0<s) (hs₁ : s≤1) : ContDiff ℝ 1 (F.force s) :=
    (hF s hs hs₁).of_le (by norm_num)
  obtain ⟨_,A,hA,hN,hP⟩ := VisitImpulseFibreInverse.native_local F hr hr₁ t hLip hk hF z.1 z.2
  obtain ⟨hV,hD⟩ := native_DCT_pair F hr hr₁ z.1 z.2 t hF₁
  refine ⟨A,hN,?_⟩
  rw [array_log F hr hr₁ hF₁ z]
  exact local_rate F hr hr₁ z.1 z.2 (velocity F hr hr₁ t z) (jacRate F hr hr₁ t z) A
    hV hD hA.symm hP

end
end ColdStartV13.VisitImpulseLocalCompactDerivative
#print axioms ColdStartV13.VisitImpulseLocalCompactDerivative.array_log
#print axioms ColdStartV13.VisitImpulseLocalCompactDerivative.rate
