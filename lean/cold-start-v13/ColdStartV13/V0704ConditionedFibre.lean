import ColdStartV13.VisitGaussianV0704ConditionedTape
import ColdStartV13.V0704NativeCacheRead
import ColdStartV13.VisitPhysicalFibreReadout

/-! The selected schedule's actual conditioned cache and native fixed
fibre are the same deterministic arithmetic read, prior to adding the
separately addressed independent output normals. -/
namespace ColdStartV13.V0704ConditionedFibre
open MeasureTheory ProbabilityTheory WithLp
open ClockScheduledHstarPrice VisitController VisitArrayConditioning VisitGaussianSupply
open VisitPhysicalFibreReadout VisitProjectionCache VisitProjectionWeights VisitCacheController
open VisitOuterArithmetic VisitDriverTape
open VisitGaussianV0704Step14CoupledImpulse (CArray)
noncomputable section
variable {d : ℕ}
local notation "E" => Space d

def cacheRead (C : Data d) (g : Vec d→Vec d) (X P : E) (b : ℝ)
    (t : ℕ) (u v : ℝ) (w : Realization d) : E :=
  let a := CArray C P t u v w
  let cache := cacheFromProjected (physicalWeights C.p (C.k/2)) (rowList a)
  P-b • toLp 2 (cachePhysicalRun C.q C.L (C.k/2-1) (ofLp X) cache.1 g cache.2
    ((source w).step C.p t).fresh).value.value

theorem actual (C : Data d) (g : Vec d→Vec d) (X P : E) (t : ℕ)
    (u v : ℝ) (w : Realization d) :
    let s := sampleLength (1/16) u v
    cacheRead C g X P (s/2) t u v w =
      fixedImpulse (p:=C.p) C.q C.L (C.k/2-1) g t (X,P) (s,w) := by
  intro s
  have hI : C.k/2-1+1=C.k/2 := by have := C.k16;omega
  have h := V0704NativeCacheRead.compare C.p1 C.q C.L (C.k/2-1) g X P t u v w
  dsimp only at h
  simp only [hI] at h
  unfold cacheRead fixedImpulse
  simp only [hI]
  exact h

end
end ColdStartV13.V0704ConditionedFibre
#print axioms ColdStartV13.V0704ConditionedFibre.actual
