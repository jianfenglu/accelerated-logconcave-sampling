import ColdStartV13.VisitStackProjectedJet
import ColdStartV13.VisitStackPureLocalSecondPrice
import ColdStartV13.VisitStackNativeLeaves

namespace ColdStartV13.VisitStackNativeLeafSecond
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitGramGeometry ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.GibbsCurvature
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitStackMixedBlockJet ColdStartV13.VisitStackProjectedJet
open ColdStartV13.VisitStackPureLocalSecondPrice ColdStartV13.VisitStackPureLocalRowPrice
open ColdStartV13.VisitStackLocalBankMatch ColdStartV13.VisitStackColumnCurvature
open ColdStartV13.VisitScheduledInverseScore
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)
local notation "S" => E×(E×E)

/-- One output component in its literal unpadded local row. This is
the checked local Hessian shape needed for adding actual blocks, not
just the padded joint row representation. -/
theorem leaf_second {B K s : ℕ} (hB : 90≤B) (hK : 16≤K) (hdy : K=2^s) (hCut : B^2≤K)
    {U : E→ℝ} {κ r : ℝ} (hk : 1≤κ) (hr : 0<r) (hr1 : r≤1)
    (hU : ContDiff ℝ 1 U) (hsc : StrongConvexOn univ κ⁻¹ U)
    (hLip : ∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀ : E) (hmode : ∀ x,U x₀≤U x) (u : Times) (b : Bool)
    (f : S→E×E) (hf : ContDiff ℝ 2 f)
    (he : ∀ x,f x=x.2+correction (posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode)
      hr hr1 u x.1 x.2)
    {X I : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [CompleteSpace X] [Fintype I]
    (e : OrthonormalBasis I ℝ X) (ψ : X→S) (x : X) (hψ : DifferentiableAt ℝ ψ x)
    (c : ℝ×(ℝ×ℝ)) (z : E) :
    let a := Precision.a B K
    let q := Precision.q B K
    let F := posteriorFrame hB hK hdy hCut hk hsc hU hLip x₀ hmode
    let H := localGram F hr hr1 (gibbs (scaledPotential U a)) u (ψ x)
    let D := fderiv ℝ (fun y=>fderiv ℝ (leaf r f) (ψ y) (scalarTriple c z)) x
    hsSq e (r • ((onePair b).comp D))≤
      9*(priceC q)^2*a*‖fderiv ℝ ψ x‖^2*(c.1^2+c.2.1^2+c.2.2^2)*H z z := by
  intro a q F H D
  let Q := (includeBlock (ι:=Fin d) (some b)).comp (onePair (d:=d) b)
  let φ := fun y : S=> includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2)))
  have hLeaf (y : S) : leaf r f y=correction F hr hr1 u y.1 (r⁻¹ • y.2) := by
    unfold leaf
    rw [he]
    abel
  have hEq : φ=Q∘leaf r f := by
    funext y
    change includeBlock (some b) (onePair b (correction F hr hr1 u y.1 (r⁻¹ • y.2))) =
      includeBlock (some b) (onePair b (leaf r f y))
    rw [hLeaf]
  have h := local_second hB hK hdy hCut hk hr hr1 hU hsc hLip x₀ hmode u b e ψ x hψ c z
  change hsSq e (r • fderiv ℝ (fun y=>fderiv ℝ φ (ψ y) (scalarTriple c z)) x)≤_ at h
  rw [hEq,post_row Q (leaf r f) (leaf_smooth r hf) (scalarTriple c z) ψ x hψ] at h
  change hsSq e (r • (Q.comp D))≤_ at h
  rw [show Q.comp D=(includeBlock (ι:=Fin d) (some b)).comp ((onePair b).comp D) by
    exact ContinuousLinearMap.comp_assoc ..,padded_hs] at h
  exact h

#print axioms leaf_second
end
end ColdStartV13.VisitStackNativeLeafSecond
