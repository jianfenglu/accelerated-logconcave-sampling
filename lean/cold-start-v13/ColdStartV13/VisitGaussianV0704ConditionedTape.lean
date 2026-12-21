import ColdStartV13.ClockScheduledDataCore
import ColdStartV13.ComparisonPhysicalDraws
import ColdStartV13.VisitCacheController

/-! The literal conditioned cache, and the literal physical noise
tape which retains all unconditioned private coordinates. No result
about the order of physical W exposure is used for these definitions. -/
namespace ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitArrayConditioning ColdStartV13.VisitProjectionWeights
open ColdStartV13.ComparisonPhysicalDraws WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

abbrev A (C : Data d) := ArraySpace (actualCount C.p (C.k/2)) d

def rootDraw (C : Data d) (a : A C) : E := readBlock (rootSlot C.p (C.k/2)) a

def decorate (C : Data d) (a : A C) (n : Noise C.p d) : Noise C.p d :=
  cacheNoise (cacheFromProjected (physicalWeights C.p (C.k/2)) (rowList a)).2 n

end
end ColdStartV13.VisitGaussianV0704Step09Chronology

namespace ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianV0704Step09Chronology
open ColdStartV13.VisitProjectionCache ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitGaussianSupply
open MeasureTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => V (Fin d)

def CArray (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Realization d) : A C :=
  conditionedPhysicalArray C.p (C.k/2) t g₁ g₂ (ofLp P) w

def CNoise (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Realization d) : Noise C.p d :=
  decorate C (CArray C P t g₁ g₂ w) ((VisitGaussianSupply.source w).step C.p t).fresh

def CRoot (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Realization d) : E :=
  rootDraw C (CArray C P t g₁ g₂ w)

theorem private_coordinates (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (w : Realization d) (path : List (Edge C.p)) (role : NoiseRole) (h : role≠.physical) :
    CNoise C P t g₁ g₂ w path role=((VisitGaussianSupply.source w).step C.p t).fresh path role := by
  cases role with
  | physical => exact (h rfl).elim
  | auxiliary => rfl
  | shift => rfl

theorem array_measurable (C : Data d) (P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    Measurable (CArray C P t g₁ g₂) := by
  let m := actualCount C.p (C.k/2)
  let J := lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  have hRaw : Measurable (fun (w : Realization d) (a : Fin m×Fin d)=>
      ((VisitGaussianSupply.source w).step C.p t).base a.1.val a.2) :=
    measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
  have hArray : Measurable (indexedArray (d:=d) C.p t m) :=
    (by fun_prop : Measurable (toLp 2 : (Fin m×Fin d→ℝ)→ArraySpace m d)).comp hRaw
  have hRep : Measurable (replaceProjection J P) := by unfold replaceProjection;fun_prop
  have hEval : replaceProjection J P ∘ indexedArray C.p t m=CArray C P t g₁ g₂ := by
    funext w
    change replaceProjection J P (indexedArray C.p t m w)=
      replaceProjection J (toLp 2 (ofLp P)) (indexedArray C.p t m w)
    rw [WithLp.toLp_ofLp]
  have h := hRep.comp hArray
  rw [hEval] at h
  exact h

end
end ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
#print axioms ColdStartV13.VisitGaussianV0704Step14CoupledImpulse.private_coordinates
#print axioms ColdStartV13.VisitGaussianV0704Step14CoupledImpulse.array_measurable
