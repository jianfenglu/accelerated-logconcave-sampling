import ColdStartV13.VisitStackActualGainLag
import ColdStartV13.VisitStackPaidRiesz

namespace ColdStartV13.VisitStackMarkAffineness
open MeasureTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitStackLocalLagLift ColdStartV13.VisitStackActualGainLag
open ColdStartV13.VisitStackPaidRiesz
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- The dependence on the literal raw array score is one fixed
continuous linear map once the physical source point is held. -/
def slope (θ : X→B≃B) (y : X×B) :
    (B→L[ℝ]ℝ)→L[ℝ]((X×B)→L[ℝ]ℝ) :=
  let D := liftMap (fun z : X×B=>θ z.1 z.2) y
  let S := ContinuousLinearMap.snd ℝ X B
  (ContinuousLinearMap.compL ℝ (X×B) B ℝ).flip (S.comp D-S)

omit [FiniteDimensional ℝ B] in
theorem mark_affine (θ : X→B≃B) (j : X×B→ℝ) (y : X×B) (p : B→L[ℝ]ℝ) :
    mark θ j y p=mark θ j y 0+slope θ y p := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [mark,slope,ContinuousLinearMap.flip_apply,ContinuousLinearMap.compL_apply,
    _root_.add_apply,ContinuousLinearMap.comp_apply,zero_apply,add_zero]

def rootInsert : Bool→X→L[ℝ](X×X)
  | false => ContinuousLinearMap.inl ℝ X X
  | true => ContinuousLinearMap.inr ℝ X X

def paidRoot (b : Bool) : ((X×X)→L[ℝ]ℝ)→L[ℝ]X :=
  (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ X (X×X) ℝ).flip (rootInsert b))

def paidPair (r : ℝ) : Option Bool→((X×(X×X))→L[ℝ]ℝ)→L[ℝ]X
  | none => (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ X (X×(X×X)) ℝ).flip (ContinuousLinearMap.inl ℝ X (X×X)))
  | some b => r⁻¹ • (toDual ℝ X).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ X (X×(X×X)) ℝ).flip
      ((ContinuousLinearMap.inr ℝ X (X×X)).comp (rootInsert b)))

theorem root_riesz (b : Bool) (q : (X×X)→L[ℝ]ℝ) : paidRoot b q=rootPaid q b := by
  cases b <;> rfl

theorem pair_riesz (r : ℝ) (b : Option Bool) (q : (X×(X×X))→L[ℝ]ℝ) :
    paidPair r b q=pairPaid r q b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

/-- The Hessian-dependent inverse term stays fixed in p. This is
the native algebra needed before invoking conditional projection. -/
theorem root (θ : X→X≃X) (j : X×X→ℝ) (y : X×X) (b : Bool) (p : X→L[ℝ]ℝ) :
    rootPaid (mark θ j y p) b = rootPaid (mark θ j y 0) b+
      ((paidRoot b).comp (slope θ y)) p := by
  calc
    _ = paidRoot b (mark θ j y p) := (root_riesz b _).symm
    _ = paidRoot b (mark θ j y 0)+paidRoot b (slope θ y p) := by
      rw [mark_affine θ j y p,map_add]
    _ = _ := by rw [root_riesz,ContinuousLinearMap.comp_apply]

theorem pair (μ : Measure X) (r u v : ℝ) (θ : X→(X×X)≃ᵐ(X×X)) (y : X×(X×X))
    (b : Option Bool) (p : (X×X)→L[ℝ]ℝ) :
    pairPaid r (pairMark μ r u v θ y p) b=pairPaid r (pairMark μ r u v θ y 0) b+
      ((paidPair r b).comp (slope (fun x=>(θ x).toEquiv) y)) p := by
  let Θ := fun x=>(θ x).toEquiv
  calc
    _ = paidPair r b (mark Θ (pairLog μ r u v θ) y p) := (pair_riesz r b _).symm
    _ = paidPair r b (mark Θ (pairLog μ r u v θ) y 0)+paidPair r b (slope Θ y p) := by
      rw [mark_affine Θ (pairLog μ r u v θ) y p,map_add]
    _ = _ := by rw [pair_riesz,ContinuousLinearMap.comp_apply]; rfl

end
end ColdStartV13.VisitStackMarkAffineness
#print axioms ColdStartV13.VisitStackMarkAffineness.mark_affine
#print axioms ColdStartV13.VisitStackMarkAffineness.root
#print axioms ColdStartV13.VisitStackMarkAffineness.pair
