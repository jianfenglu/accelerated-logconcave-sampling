import ColdStartV13.VisitUniformNodalInverse
import ColdStartV13.VisitInitialArrayMarkPrices
namespace ColdStartV13.VisitInitialArrayUniformInverse
open Set
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitLiteralTimeVelocity
open ColdStartV13.VisitInitialArrayMarkPrices ColdStartV13.VisitFullArrayChart ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.Precision ColdStartV13.GibbsCurvature
open scoped NNReal
noncomputable section
set_option maxHeartbeats 650000
theorem row_lip {d n : ℕ} (R : Space d→L[ℝ]ArraySpace n d) (B : NNReal) :
    ∃ K : NNReal,∀ (e : Space d→Space d→Space d),
      LipschitzWith B (Function.uncurry e) → LipschitzWith K (replaceRow R e) := by
  let P := proj R
  let I := inj R
  let Q := R.adjoint.comp (ContinuousLinearMap.snd ℝ (Space d) (ArraySpace n d))
  refine ⟨1+‖I‖₊*(B*‖P‖₊+‖Q‖₊),?_⟩
  intro e he
  have h := LipschitzWith.id.add (I.lipschitzWith.comp ((he.comp P.lipschitzWith).sub Q.lipschitzWith))
  have eq : replaceRow R e=fun z : State d n=>z+I (e (P z).1 (P z).2-Q z) := by
    funext z; apply Prod.ext
    · change z.1=z.1+0; simp
    · rfl
  rw [eq]; exact h

/-- One constant bounds the actual full-array inverse and forward chart across
all physical times. The map is the literal time interpolation, not merely
another law-preserving diffeomorphism. -/
theorem actual_uniform {d n A K s : ℕ} {κ : ℝ} (hA : 90≤A) (hK : 16≤K) (hdy : K=2^s) (hCut : A^2≤K)
    {U : Space d→ℝ} (hk : 1≤κ) (hSC : StrongConvexOn univ κ⁻¹ U) (hU : ContDiff ℝ 1 U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖) (x₀ : Space d) (hmode : ∀ x,U x₀≤U x)
    (R : Space d→L[ℝ]ArraySpace n d) (hR : R.adjoint.comp R=ContinuousLinearMap.id ℝ (Space d)) :
    let F := posteriorFrame hA hK hdy hCut hk hSC hU hLip x₀ hmode
    let hp := (scheduled_row_inputs hA hK hdy hCut).1
    ∃ B : NNReal,∀ t∈Icc (0:ℝ) (1/2),∃ e : State d n≃State d n,
      (∀ z,e z=chartT F hp R (t,z)) ∧ LipschitzWith B (⇑e) ∧ LipschitzWith B (⇑e.symm) := by
  intro F hp
  obtain ⟨J,hJ⟩ := VisitUniformNodalInverse.actual hA hK hdy hCut hk hSC hU hLip x₀ hmode
  obtain ⟨B,hB⟩ := row_lip R J
  refine ⟨B,?_⟩
  intro t ht
  have ht' : 2*t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨e,he,hf,hi⟩ := hJ (2*t) ht'
  refine ⟨rowEquiv R hR e,?_ ,hB _ hf,hB _ hi⟩
  intro z
  change replaceRow R (fun x z=>e x z) z=_
  apply Prod.ext
  · rfl
  · change z.2+R (e z.1 (R.adjoint z.2)-R.adjoint z.2)=_
    rw [he]; rfl
end
end ColdStartV13.VisitInitialArrayUniformInverse
#print axioms ColdStartV13.VisitInitialArrayUniformInverse.actual_uniform
