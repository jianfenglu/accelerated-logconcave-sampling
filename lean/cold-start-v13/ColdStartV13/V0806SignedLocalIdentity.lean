import ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint
import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryGridOmega
import ColdStartV13.VisitStackAuxiliaryPaidCoordinates
import ColdStartV13.VisitStackActualGainLag
import ColdStartV13.VisitStackAuxiliaryNativeBare
import ColdStartV13.VisitCoefficientLocalZeroFibre

namespace ColdStartV13.V0806SignedLocalMark
open Set Finset MeasureTheory ProbabilityTheory InformationTheory ContinuousLinearMap
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.VisitProjectionWeights ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientJointHessianPrice ColdStartV13.VisitCoefficientQuietDirections
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientNativeChartData
open ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitCoefficientMaterialAdjoint ColdStartV13.VisitCoefficientMaterialLaw
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitCoefficientNativeTwoFields
open ColdStartV13.VisitCoefficientZeroLaw ColdStartV13.VisitCoefficientZeroAdjoint
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientLocalPiolaLift
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitScheduledPhysicalScore ColdStartV13.VisitStackAuxiliaryWeightedN
open ColdStartV13.VisitStackAuxiliaryNativeBare (gaussian_row)
open ColdStartV13.VisitStackAuxiliaryBareGeometry ColdStartV13.VisitStackAuxiliaryBareGridPoint
open ColdStartV13.VisitStackAuxiliaryGridOmega ColdStartV13.VisitStackAuxiliaryPaidCoordinates
open ColdStartV13.VisitStackActualGainLag ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitStackPaidRiesz
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.VisitCoefficientBlockExtraction
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "W" => V (Option Bool×Fin d)

open ColdStartV13.VisitCoefficientMaterialAdjoint (residual)
open ColdStartV13.VisitStackAuxiliaryNonzeroAdjoint (pA pair_contraction)
open ColdStartV13.VisitStackAuxiliaryNativeBare (direction_eq)
open ColdStartV13.VisitCoefficientReadJets (z normalizedRead)
open ColdStartV13.VisitCoefficientZeroAdjoint (phi)
open ColdStartV13.VisitCoefficientLocalPiolaLift (direction)
open InformationTheory

/-- The Gaussian Piola formula and the old momentum action at a
*nonzero* original local coefficient are the two summands of one
Eulerian score. This identity permits both signed gains and an arbitrary
fitted clock, without choosing a new mark or dividing by the length. -/
theorem row (C : Data d) (μ : Measure X) [IsProbabilityMeasure μ] (x : X)
    (i : Root C.p) (a : Prefix C.p C.H) (ζ : Reduction C.p C.H) (τ s : ℝ)
    {p : ℝ} (hp : 10≤p) {g₁ g₂ : ℝ} (hg : g₁^2+g₂^2<1) (u : Times) :
    let l := List.ofFn a.2
    let r := radius C.q i.val l
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    let j := nodeSlot C i a
    let β := gain p
    let e := full β (localRetained ζ j s τ)
    let P := localP (d:=d) j
    let T := chart C.frame r x i.val l j
    let F := physicalN none r (fittedRows C.frame hr.1 hr.2 0 (pairWeights C.p r C.q C.L u))
    ∀ (θ : X→B≃ᵐB) (_ : ∀α b,θ α b=b+correction C.frame hr.1 hr.2 u α b)
      (y : ArraySpace (Total C.p C.H+1) d) (k : Option Bool×Fin d),
      let α := center C.frame x i.val l y
      let a₀ := (α,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
      let B₀ := Bsrc C x r g₁ g₂ i.val l j θ
      residual μ β e (B₀ k) (Nrow T P F k) y =
        pairPaid r (pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ a₀ (pA μ β e j y)) k.1 k.2 := by
  intro l r hr j β e P T F θ hθ y k α a₀ B₀
  let ψ := fun w : X×B=>θ w.1 w.2
  let v := direction r (basisDir k)
  let z := a₀.2
  let N := Nrow T P F k
  let J := pairLog (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ
  obtain ⟨hT,_,_,hclosed,_,_,_⟩ := VisitCoefficientNativeChartData.native C x r i.val l j (slot_at C i a) ζ β s τ
  have hcl : (fderiv ℝ T y).comp P.adjoint=P.comp P.adjoint := ContinuousLinearMap.ext (hclosed y)
  have h₉₀ : 90≤C.A := by have := C.hA; omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score h₉₀ C.k16 rfl C.cut C.hk hr.1 hr.2 C.hU C.hsc
    C.hlip C.x₀ C.hmode (0:X) u (0:W)).1
  have hF : ContDiff ℝ 2 F := (VisitCoefficientScoreSmooth.physical none r _ f hf hd hiD).of_le (by simp)
  have hG : ((fderiv ℝ J a₀).comp (liftMap ψ a₀)) v = B₀ k y-gauss F P k (T y) (P y) :=
    VisitStackAuxiliaryNativeBare.gaussian_row C hr.1 hr.2 hg u θ hθ j α z k
  have hTape : VisitCoefficientPairPiola.R d (phi F k (T y))=
      (VisitFreshPiola.lift ψ a₀ v).2-v.2 :=
    VisitStackAuxiliaryNativePiola.tape C hr.1 hr.2 u θ hθ k α z
  have hA := pair_contraction μ β e j T F k y
  have hM : pairMark (gibbs (scaledPotential C.U C.a)) r g₁ g₂ θ a₀ (pA μ β e j y) v=
    ((fderiv ℝ J a₀).comp (liftMap ψ a₀)) v+pA μ β e j y ((VisitFreshPiola.lift ψ a₀ v).2-v.2) := rfl
  rw [VisitStackAuxiliaryNonzeroAdjoint.compressed μ (VisitCoefficientActiveBudget.physical_gain hp).2.2
    e (B₀ k) T P F k y (hT.differentiable (by simp) y) hF hcl,←hG,hA,hTape,←hM]
  rw [show v=testDirection r k from direction_eq r k]
  exact VisitStackAuxiliaryPaidCoordinates.coordinate hr.1.ne' _ k

/-- The original measured cost of the fitted local score at an auxiliary
cube or a zero-gain stage, with every radius-paid coordinate included. -/
def markEnergy (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (k : Option (Cube C.p)) (θ : X→B≃ᵐB) (τ s : ℝ) (x : X) (p : ℝ) : ℝ≥0∞ :=
  let j := nodeSlot C i a
  let l := List.ofFn a.2
  let r := radius C.q i.val l
  let β := gain p
  let e := full β (localRetained ζ j s τ)
  let μ := Λ.condKernel x
  let μ₀ := gibbs (scaledPotential C.U C.a)
  ∫⁻y,let a₀ := (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
    let M := pairMark μ₀ r (pairG₁ C.q k) (pairG₂ C.q C.L k) θ a₀ (pA μ β e j y)
    ENNReal.ofReal (∑b : Option Bool,‖pairPaid r M b‖^2)
    ∂(VisitRetainedArrayBayes.sourceRetainedJoint μ (VisitCoefficientSourceBochner.axis β e) β).fst

theorem energy_eq (C : Data d) (i : Root C.p) (a : Prefix C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (ζ : Reduction C.p C.H)
    (k : Option (Cube C.p)) (u : Times) (θ : X→B≃ᵐB) :
    let l := List.ofFn a.2
    let hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
    (∀x z,θ x z=z+correction C.frame hr.1 hr.2 (pairTimes u k) x z) →
    ∀τ s x {p : ℝ},10≤p →
    markEnergy C i a Λ ζ k θ τ s x p=VisitStackAuxiliaryGridOmega.energy C i a Λ ζ k u θ τ s x p := by
  intro l hr hθ τ s x p hp
  let j := nodeSlot C i a
  let r := radius C.q i.val l
  let β := gain p
  let e := full β (localRetained ζ j s τ)
  let μ := Λ.condKernel x
  let μ₀ := gibbs (scaledPotential C.U C.a)
  apply lintegral_congr
  intro y
  apply congrArg ENNReal.ofReal
  let a₀ := (center C.frame x i.val l y,readBlock (noise j).castSucc y,readBlock (active j).castSucc y)
  let M := pairMark μ₀ r (pairG₁ C.q k) (pairG₂ C.q C.L k) θ a₀ (pA μ β e j y)
  change ∑b : Option Bool,‖pairPaid r M b‖^2=_
  rw [←VisitStackAuxiliaryPaidCoordinates.sum_sq hr.1.ne' M]
  apply Finset.sum_congr rfl
  intro b _
  rw [VisitStackAuxiliaryPaidCoordinates.coordinate hr.1.ne' M b]
  exact congrArg (fun w : ℝ=>w^2) (row C μ x i a ζ τ s hp (pair_disk C k)
    (pairTimes u k) θ hθ y b).symm


end
end ColdStartV13.V0806SignedLocalMark
#assert_standard_axioms ColdStartV13.V0806SignedLocalMark.row
#assert_standard_axioms ColdStartV13.V0806SignedLocalMark.energy_eq
