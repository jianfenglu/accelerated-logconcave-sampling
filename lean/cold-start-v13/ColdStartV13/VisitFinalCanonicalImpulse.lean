import ColdStartV13.ComparisonLengthContinuous
import ColdStartV13.ScheduledComparisonLaw

/-! Exact law bridge from the corrected native force impulse after
conditioning to the original fixed-length comparison driver. This
is positional algebra on the original paired arrays, not an estimate. -/
namespace ColdStartV13.VisitFinalCanonicalImpulse
open Real Set MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonTableRead
open ColdStartV13.ComparisonTableTree ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitRankOneGaussian
noncomputable section
variable {p d : ℕ} {q L : ℝ}
local notation "X" => Space d

/-- The law of the two arrays read by the native ideal impulse; only
the first (root/active/spare) has momentum inserted along the actual
physical direction. No W tag is altered. -/
def conditionedPairLaw (H : ℕ) (P : X) (g₁ g₂ : ℝ) : Measure (ArraySpace (actualCount p H) d×ArraySpace (actualCount p H) d) :=
  ((stdGaussian (ArraySpace (actualCount p H) d)).map (replaceProjection (lift (actualDirection p H g₁ g₂)) P)).prod
    (stdGaussian (ArraySpace (actualCount p H) d))

def afterProjection (F : Frame p q L X) (H n : ℕ) (x P : X) (b : ℝ) (a : ArraySpace (actualCount p H) d×ArraySpace (actualCount p H) d) : X :=
  impulse F n b x P (readBlock (rootSlot p H) a.1)
    (fun j=>readBlock (pickSlot H j) a.2) (fun j=>readBlock (pickSlot H j) a.1)

theorem native_equation (F : Frame p q L X) (n : ℕ) (x P : X)
    (g₁ g₂ : ℝ) (a : ArraySpace (actualCount p (n+1)) d×ArraySpace (actualCount p (n+1)) d) :
    let s := sampleLength (1/16) g₁ g₂
    impulseAtLength F n s ((x,P),a) =
      afterProjection F (n+1) n x P ((1/2)*s)
        (replaceProjection (lift (actualDirection p (n+1) g₁ g₂)) P a.1,a.2) := by
  intro s
  rw [show (1/2:ℝ)*s=s/2 by ring]
  unfold impulseAtLength projectedAt afterProjection
  rw [directionAtLength_actual p (n+1) g₁ g₂]
  rfl

theorem afterProjection_measurable (F : Frame p q L X) (n : ℕ) (x P : X) (b : ℝ) :
    Measurable (afterProjection F (n+1) n x P b) := by
  obtain ⟨C,hC⟩ := rawRead_lipschitz F n
  let f := rawRead F n ∘ fun w : ArraySpace (actualCount p (n+1)) d×ArraySpace (actualCount p (n+1)) d=>((x,P),w)
  have hf : Measurable f := hC.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  exact measurable_const.sub (hf.const_smul b)

/-- Exact same canonical native comparison impulse and the callable
fixed-length comparison driver; H is abstracted once so the genuine
H=C.k/2, n=C.k/2−1 payload has only a proof-irrelevant relabel. -/
theorem actual (F : Frame p q L X) (n H : ℕ) (hH : H=n+1) (x P : X) (g₁ g₂ : ℝ) :
    let s := sampleLength (1/16) g₁ g₂
    ((baseLaw p (n+1) d).map (fun z=>impulseAtLength F n s ((x,P),z))) =
      (conditionedPairLaw (p:=p) H P g₁ g₂).map (afterProjection F H n x P ((1/2)*s)) := by
  subst H
  intro s
  let B := ArraySpace (actualCount p (n+1)) d
  let R : B→B := replaceProjection (lift (actualDirection p (n+1) g₁ g₂)) P
  have hR : Measurable R := by unfold R replaceProjection; fun_prop
  have hU := afterProjection_measurable F n x P ((1/2)*s)
  change (((stdGaussian B).prod (stdGaussian B)).map
    (fun z=>impulseAtLength F n s ((x,P),z))) =
    ((((stdGaussian B).map R).prod (stdGaussian B)).map (afterProjection F (n+1) n x P ((1/2)*s)))
  have hMap := Measure.map_prod_map (stdGaussian B) (stdGaussian B) hR
    (measurable_id : Measurable (id : B→B))
  rw [Measure.map_id] at hMap
  rw [hMap,Measure.map_map hU (hR.prodMap measurable_id)]
  congr 1
  funext z
  exact native_equation F n x P g₁ g₂ z

end
end ColdStartV13.VisitFinalCanonicalImpulse
#print axioms ColdStartV13.VisitFinalCanonicalImpulse.native_equation
#print axioms ColdStartV13.VisitFinalCanonicalImpulse.actual
