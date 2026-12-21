import ColdStartV13.VisitEdropActualNoiseColumn
import ColdStartV13.VisitImpulseSourceEntropy

namespace ColdStartV13.VisitEdropOriginalPairPack
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitTerminalAllNodeTape ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitImpulseSourceEntropy ColdStartV13.VisitRankOneGaussian
open ColdStartV13.VisitEdropActualNoiseColumn ColdStartV13.VisitEdropActualNoiseLayout
open ColdStartV13.VisitMeanForceGaussianPairRows ColdStartV13.VisitMeanForceOriginalPairProjection
open ColdStartV13.ComparisonLengthContinuous ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitLocalActualRayEnvelope
noncomputable section
variable {p h d : ℕ}
local notation "X" => Space d
local notation "E" => State d (M p h)
local notation "I" => Input p (h+1) d

/-- The physical pair's actual original passed momenta populate the
literal native layout, never a deterministic reconstructed entrance. -/
def compiled (g₁ g₂ : ℝ) (a : I) : E :=
  (a.1.1,gather (layout (p:=p) (h:=h)) (replaceProjection
    (lift (actualDirection p (h+1) g₁ g₂)) a.1.2 a.2.1,a.2.2))

/-- Exactly the original X, momentum P (including its old spare), and
every used internal Gaussian bank read observed however one packs it. -/
theorem actual (hp : 1≤p) (g₁ g₂ : ℝ) (a : I) :
    let z := compiled g₁ g₂ a
    z.1=a.1.1 ∧
      (lift (d:=d) (nativeAxis p h g₁ g₂)).adjoint z.2=a.1.2 ∧
      pack p h d z=source g₁ g₂ a := by
  intro z
  let u : Old p h→ℝ := actualDirection p (h+1) g₁ g₂
  let G : ArraySpace (actualCount p (h+1)) d := replaceProjection (lift u) a.1.2 a.2.1
  let L := layout (p:=p) (h:=h)
  have hAxis : column L u=nativeAxis p h g₁ g₂ := by
    change column (layout (p:=p) (h:=h)) (actualDirection p (h+1) g₁ g₂)=_
    rw [←directionAtLength_actual]
    exact VisitEdropActualNoiseColumn.actual g₁ g₂
  have hP : (lift (d:=d) (nativeAxis p h g₁ g₂)).adjoint z.2=a.1.2 := by
    change (lift (d:=d) (nativeAxis p h g₁ g₂)).adjoint (gather L (G,a.2.2))=_
    have hRead : (lift (d:=d) (column L u)).adjoint (gather L (G,a.2.2))=
        (lift (d:=d) u).adjoint G :=
      VisitMeanForceOriginalPairProjection.read L (leftEmb (p:=p) (h:=h))
        (layout_left (p:=p) (h:=h)) (outside_left (p:=p) (h:=h)) u (G,a.2.2)
    rw [←hAxis,hRead]
    exact read_replacement (lift u) (lift_isometry _
      (actualDirection_unit_sum hp (h+1) g₁ g₂)) _ _
  refine ⟨rfl,hP,?_⟩
  refine Prod.ext (Prod.ext rfl ?_) ?_
  · change readBlock (slot (p:=p) (h:=h) none) (gather L (G,a.2.2))=
      readBlock (rootSlot p (h+1)) G
    ext k
    simp only [readBlock_apply]
    exact gather_left L (G,a.2.2) (native_root (p:=p) (h:=h)) k
  · funext w
    refine Prod.ext ?_ ?_
    · change readBlock (slot (some (.inl w))) (gather L (G,a.2.2))=
        readBlock (pickSlot (h+1) (key w)) a.2.2
      ext k
      simp only [readBlock_apply]
      exact gather_right L (G,a.2.2) (native_W w) k
    · change readBlock (slot (some (.inr w))) (gather L (G,a.2.2))=
        readBlock (pickSlot (h+1) (key w)) G
      ext k
      simp only [readBlock_apply]
      exact gather_left L (G,a.2.2) (native_G w) k

end
end ColdStartV13.VisitEdropOriginalPairPack
#print axioms ColdStartV13.VisitEdropOriginalPairPack.actual
