import ColdStartV13.VisitArrayConditioning
import ColdStartV13.VisitCacheController
import ColdStartV13.VisitScheduledDriver

/-! In a frozen physical step the executable's actual cached and conditioned
array gives exactly the same off-tree impulse as the original scalar-length
pre-output fibre read. This is a deterministic arithmetic identity. -/
namespace ColdStartV13.V0704NativeCacheRead
open WithLp MeasureTheory
open VisitController VisitArrayConditioning VisitCacheController VisitScheduledDriver
open VisitProjectionCache VisitProjectionWeights VisitGaussianSupply VisitOuterArithmetic
noncomputable section
variable {d p : ℕ}
local notation "E" => Space d

/-- Density-gradient measurability survives the native unbundled vector read. -/
theorem vectorMeasurable {g : Vec d→Vec d} {a : NNReal}
    (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E))) : Measurable g := by
  exact (WithLp.measurable_ofLp 2 (Vec d)).comp
    (hg.continuous.measurable.comp (WithLp.measurable_toLp 2 (Vec d)))

theorem compare (hp : 1≤p) (q L : ℝ) (k : ℕ) (g : Vec d→Vec d) (X P : E)
    (t : ℕ) (u v : ℝ) (w : Realization d) :
    let H := k+1
    let s := sampleLength (1/16) u v
    let rows := conditionedPhysicalArray p H t u v (ofLp P) w
    let raw := (source w).step p t
    let cf := cacheFromProjected (physicalWeights p H) (rowList rows)
    let c := cacheFromProjected (physicalWeights p H) (conditionalArray (ofLp P)
      (projectionDirection s ((physicalWeights p H).map Prod.snd)) (physicalFrame H raw).base)
    P-(s/2) • toLp 2 (cachePhysicalRun q L k (ofLp X) cf.1 g cf.2 raw.fresh).value.value =
    P-(s/2) • toLp 2 (physicalTraverse q L k (ofLp X) c.1 g (cacheNoise c.2 raw.fresh)).value := by
  intro H s rows raw cf c
  have hc : c=cf :=
    (prepareCacheRun_exact hp H (ofLp P) s (rowList (indexedArray p t (actualCount p H) w))).symm.trans
      (preparedCache_exact_conditionedArray hp H t u v (ofLp P) w)
  rw [cachePhysicalRun_exact hp,hc]

end
end ColdStartV13.V0704NativeCacheRead
#print axioms ColdStartV13.V0704NativeCacheRead.compare
