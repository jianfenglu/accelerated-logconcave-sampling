import ColdStartV13.VisitCoefficientLocalBareDirection
import ColdStartV13.VisitStackAuxiliaryPreadjoint

namespace ColdStartV13.VisitStackAuxiliaryBareDirection
open Set MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitProjectionWeights
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitCoefficientLocalBareDirection
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitLocalMomentumTableEnergy
open ColdStartV13.VisitStackAuxiliaryPreadjoint ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open scoped ContDiff
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B

/-- The frozen-center fitted signed preadjoint on the true source
moving-coefficient direction. There is no earlier-center component
and no angular/gain averaging hidden under the direction test. -/
theorem actual (C : Data d) (x : X) (r g₁ g₂ : ℝ) (i : Clock C.p) (l : List (Clock C.p))
    (j : Fin (size C.p C.H)) (hj : ((physicalWeights C.p C.H).get j).1=nodePath i l)
    (ζ : Reduction C.p C.H) {s θ β p : ℝ} (hs : s∈Ioc (0:ℝ) (1/16))
    (hθ : θ∈Icc (0:ℝ) 1) (μ : Measure X) (hp : 1≤p) (hβ : β^2=p/(1+p))
    (y : ArraySpace (Total C.p C.H+1) d) (Θ : X→B→B) (Q Q₀ : X→X) :
    let e := full β (localRetained ζ j s θ)
    let h := tangent β (localRetained ζ j s θ) (localDirection ζ j s)
    let T := chart C.frame r x i l j
    let Z := z μ β (normalizedRead β e y)
    let η := s*reduced C.p C.H ζ j
    let α := center C.frame x i l y
    let A := (marksCLM d (T y)).ofLp
    let F := fun x=>preadjoint r g₁ g₂ (Θ x) Q x (Q₀ x)
    let b := fun v : ArraySpace (Total C.p C.H+1) d=>F (center C.frame x i l v) ((marksCLM d (T v)).ofLp)
    DifferentiableAt ℝ b y → DifferentiableAt ℝ (F α) A →
      fderiv ℝ b y (velocity μ β e h y)=fderiv ℝ (F α) A (along 0 η Z) := by
  intro e h T Z η α A F b hb hF
  let I := WithLp.prodContinuousLinearEquiv 2 ℝ X X
  let M : WithLp 2 B := marksCLM d (T y)
  have hF' : DifferentiableAt ℝ (F α) (I M) := hF
  have hc : HasFDerivAt ((F α) ∘ (I : WithLp 2 B→B))
      ((fderiv ℝ (F α) (I M)).comp I.toContinuousLinearMap) M :=
    hF'.hasFDerivAt.comp M I.hasFDerivAt
  have h₁ := actual_local_motion C x r i l j hj ζ hs hθ μ hp hβ y (fun a z=>F a (I z))
    hb hc.differentiableAt
  change fderiv ℝ b y (velocity μ β e h y)=
    fderiv ℝ ((F α) ∘ (I : WithLp 2 B→B)) M (WithLp.toLp 2 (0,η • Z)) at h₁
  rw [hc.fderiv,ContinuousLinearMap.comp_apply] at h₁
  exact h₁.trans (congrArg (fun v : B=>fderiv ℝ (F α) A v) (show
    I (WithLp.toLp 2 (0,η • Z))=along 0 η Z from by
      exact Prod.ext (zero_smul ℝ Z).symm rfl))
end
end ColdStartV13.VisitStackAuxiliaryBareDirection
#print axioms ColdStartV13.VisitStackAuxiliaryBareDirection.actual
