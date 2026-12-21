import ColdStartV13.VisitStackAuxiliaryNativePiola
import ColdStartV13.VisitStackAuxiliaryPaidCoordinates
import ColdStartV13.VisitStackAuxiliaryPreadjoint
import ColdStartV13.VisitFreshScheduledLag

namespace ColdStartV13.VisitStackAuxiliaryNativeBare
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open ColdStartV13.GaussianSobolev (V basisDir)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitFreshPhysicalTriple ColdStartV13.VisitFreshPiola
open ColdStartV13.VisitFreshOutputEnergy ColdStartV13.VisitFreshLiteralPair
open ColdStartV13.VisitFreshLocalRows ColdStartV13.VisitFreshPullback
open ColdStartV13.VisitCoefficientLocalPiolaLift ColdStartV13.VisitCoefficientPairPiola
open ColdStartV13.VisitCoefficientZeroAdjoint ColdStartV13.VisitCoefficientLocalZeroFibre
open ColdStartV13.VisitStackAuxiliaryNativePiola ColdStartV13.VisitStackAuxiliaryPreadjoint
open ColdStartV13.VisitStackAuxiliaryPaidCoordinates
open ColdStartV13.VisitStackAuxiliaryWeightedN ColdStartV13.VisitScheduledPhysicalScore
open ColdStartV13.VisitCoefficientBlockExtraction ColdStartV13.VisitProjectionWeights
open ColdStartV13.VisitScoreBlockCoordinates ColdStartV13.ImplicitRowBlockLift
open ColdStartV13.GaussianObservationTwo ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open scoped ContDiff RealInnerProductSpace
open ColdStartV13.ClockScheduledRetainedColumn
noncomputable section
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X
local notation "Y" => X×B
local notation "W" => V (Option Bool×Fin d)

def pick (k : Option Bool×Fin d) (w : Y) : ℝ :=
  match k.1 with
  | none => w.1 k.2
  | some false => w.2.1 k.2
  | some true => w.2.2 k.2

/-- Typed coordinate read of the original radius-paid direction. -/
theorem direction_eq (r : ℝ) (k : Option Bool×Fin d) :
    VisitCoefficientLocalPiolaLift.direction r (basisDir k)=testDirection r k := by
  rcases k with ⟨_|b,k⟩
  · simp [VisitCoefficientLocalPiolaLift.direction,VisitCoefficientPairPiola.R,testDirection,
      projectBlock_basis]
  · cases b <;> simp [VisitCoefficientLocalPiolaLift.direction,VisitCoefficientPairPiola.R,
      testDirection,projectBlock_basis]

/-- The original three components of the compensated pre-adjoint are
tested with the physical inverse-radius factors, never with 1/r on
the center. -/
theorem paid_components {r : ℝ} (hr : r≠0) (a q : X) (b c : X)
    (g₁ g₂ : ℝ) (k : Option Bool×Fin d) :
    let v := VisitCoefficientLocalPiolaLift.direction r (basisDir k)
    pick k (a,r⁻¹ • (b,c)+along g₁ g₂ q)=
      inner ℝ a v.1+inner ℝ (b+(r*g₁) • q) v.2.1+
        inner ℝ (c+(r*g₂) • q) v.2.2 := by
  intro v
  have hv : v=testDirection r k := direction_eq r k
  rw [hv]
  have inner_basis (w : X) (j : Fin d) : inner ℝ w (basisDir j)=w j := by
    simp [basisDir,EuclideanSpace.inner_single_right]
  have paid (w : X) (g : ℝ) (j : Fin d) :
      inner ℝ (w+(r*g) • q) (r⁻¹ • basisDir j)=r⁻¹*w j+g*q j := by
    rw [real_inner_smul_right,inner_basis]
    change r⁻¹*(w j+(r*g)*q j)=r⁻¹*w j+g*q j
    rw [mul_add,←mul_assoc r⁻¹ (r*g) (q j),←mul_assoc r⁻¹ r g,inv_mul_cancel₀ hr,one_mul]
  rcases k with ⟨_|tag,j⟩
  · simp [pick,testDirection,inner_basis]
  · cases tag
    · simpa [pick,testDirection,along,PiLp.smul_apply,smul_eq_mul] using (paid b g₁ j).symm
    · simpa [pick,testDirection,along,PiLp.smul_apply,smul_eq_mul] using (paid c g₂ j).symm

/-- Pair log at an arbitrary genuine signed original readout, with
its actual Gaussian-adjoint matrix and original radius-paid bare
field. This is pointwise, before any precision or length averaging. -/
theorem gaussian_row (C : Data d) {r g₁ g₂ : ℝ} (hr : 0<r) (hr1 : r≤1) (hg : g₁^2+g₂^2<1)
    (u : Times) (θ : X→B≃ᵐB) (hθ : ∀x z,θ x z=z+correction C.frame hr hr1 u x z)
    (j : Fin (size C.p C.H)) (x : X) (z : B) (k : Option Bool×Fin d) :
    let μ := gibbs (scaledPotential C.U C.a)
    let ψ := fun y : Y=>θ y.1 y.2
    let P := fittedRows C.frame hr hr1 0 (pairWeights C.p r C.q C.L u)
    let N := physicalN none r P
    let J := fun y : Y=>chartLog gaussianPairPDF
      (fun w=>gaussianPairPDF w*pairForceWeight μ y.1 r g₁ g₂ w) (θ y.1)
      (fderiv ℝ (θ y.1)) y.2
    let Q := meanForce μ (scaledPotential C.U C.a) (r*noiseScale g₁ g₂)
    let Q₀ := meanForce μ (scaledPotential C.U C.a) r x
    let v := VisitCoefficientLocalPiolaLift.direction r (basisDir k)
    ((fderiv ℝ J (x,z)).comp (liftMap ψ (x,z))) v=
      pick k (preadjoint r g₁ g₂ (θ x) Q x Q₀ z)-
        gauss N (localP (d:=d) j) k (Y0 r x z.1 z.2) (slots z.1 z.2) := by
  intro μ ψ P N J Q Q₀ v
  have hA : 90≤C.A := by have := C.hA;omega
  obtain ⟨f,hf,hd,hiD⟩ := (physical_score hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip
    C.x₀ C.hmode (0:X) u (0:W)).1
  have hN : ContDiff ℝ 2 N :=
    (VisitCoefficientScoreSmooth.physical none r P f hf hd hiD).of_le (by simp)
  have H := VisitFreshScheduledLag.local_row hA C.k16 rfl C.cut C.hk hr hr1 C.hsc C.hU C.hlip
    C.x₀ C.hmode u hg θ hθ (x,z) v
  let q := Q (x+r • gainRead g₁ g₂ (θ x z))
  have hb := paid_components hr.ne' (q-Q₀) q ((θ x z).1-z.1) ((θ x z).2-z.2) g₁ g₂ k
  have hga := VisitCoefficientPairPiola.compressed j N hN k r x z
  have he : VisitCoefficientPairPiola.tape N k r x =
      fun z'=>(VisitFreshPiola.lift ψ (x,z') v).2-v.2 :=
    funext (VisitStackAuxiliaryNativePiola.tape C hr hr1 u θ hθ k x)
  rw [hga,he]
  have hbare : pick k (preadjoint r g₁ g₂ (θ x) Q x Q₀ z)=
      inner ℝ (q-Q₀) v.1+inner ℝ ((θ x z).1-z.1+(r*g₁) • q) v.2.1+
        inner ℝ ((θ x z).2-z.2+(r*g₂) • q) v.2.2 := by
    exact hb
  rw [hbare]
  exact H
end
end ColdStartV13.VisitStackAuxiliaryNativeBare
#print axioms ColdStartV13.VisitStackAuxiliaryNativeBare.direction_eq
#print axioms ColdStartV13.VisitStackAuxiliaryNativeBare.paid_components
#print axioms ColdStartV13.VisitStackAuxiliaryNativeBare.gaussian_row
