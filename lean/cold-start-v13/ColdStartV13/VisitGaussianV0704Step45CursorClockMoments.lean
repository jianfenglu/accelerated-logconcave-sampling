import ColdStartV13.VisitGaussianV0704Step44PhysicalPacketProjection
import ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
import ColdStartV13.VisitGaussianV0704NativeCacheMoments

namespace ColdStartV13.VisitGaussianV0704Step45CursorClockMoments
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeLayout
open ColdStartV13.VisitGaussianOffTreeReturnRMS ColdStartV13.VisitGaussianPhysicalBranch
open ColdStartV13.VisitGaussianOffTreeFiniteReplay ColdStartV13.VisitGaussianOffTreeFreshHistory
open ColdStartV13.VisitGaussianV0704Step03PhysicalPacket
open ColdStartV13.VisitGaussianV0704Step09Chronology (A)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step25PhysicalRowEnergy (of_std)
open ColdStartV13.VisitGaussianV0704Step28AuxiliaryPrice ColdStartV13.VisitGaussianV0704Step31HistoryProduct
open ColdStartV13.VisitGaussianV0704Step32HistoryReplay ColdStartV13.VisitGaussianV0704Step33MeasuredCursor
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRankOneGaussian ColdStartV13.VisitGaussianSupply
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "γ" => stdGaussian E

set_option maxHeartbeats 450000 in
/-- Native W is standard in either occupied task. On an auxiliary
visit its literal G is also standard; on a physical visit it is
the unchanged conditioned cache row and costs ‖P‖+√d. This uses
only actual original coordinate products, not an independent copy
of the conditioned cache or an assumed law of the entering table. -/
theorem actual (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    {b k : ℕ} {cfg : Config C.p d} {past : List (ColdStartV13.VisitGaussianV0704Step29AncestorRequests.Slot C.p)}
    (U : Cursor C b (k+1) cfg past) (task : cfg.task≠.decode)
    (P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    let μ:=baseMeasure d
    let pair:=fun w : Realization d=>step C B (CNoise C P t g₁ g₂ w) k
      (VisitGaussianV0704Step33MeasuredCursor.actual U P t g₁ g₂ w)
    let W:=fun w=>(pair w).W
    let G:=fun w=>(pair w).G
    MemLp W 2 μ ∧ lpNorm W 2 μ=Real.sqrt (d:ℝ) ∧
      MemLp G 2 μ ∧ lpNorm G 2 μ≤‖P‖+Real.sqrt (d:ℝ) := by
  intro ν pair W G
  let μ:=historyLaw C P g₁ g₂ past
  let Z := Measure.pi (fun _ : Slot C (k+1) cfg=>γ)
  let ent := entry C P t g₁ g₂ past
  let n := CNoise C P t g₁ g₂
  have hm : Measurable (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P) := by
    unfold replaceProjection
    fun_prop
  let : IsProbabilityMeasure ((stdGaussian (A C)).map
      (replaceProjection (lift (actualDirection C.p (C.k/2) g₁ g₂)) P)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  let : IsProbabilityMeasure μ := by unfold μ historyLaw;infer_instance
  have hSource : HasLaw (fun w=>(ent w,project C (k+1) cfg (n w))) (μ.prod Z) ν :=
    VisitGaussianV0704Step31HistoryProduct.actual C P t g₁ g₂ U.family.ready past U.owned
  by_cases aux : cfg.task=.auxiliary
  · have hPair := pull ν μ C B bank U.state U.family U.consistent aux ent n hSource
    have hX := (measurePreserving_snd (μ:=μ) (ν:=Measure.prod γ γ)).hasLaw.comp hPair
    have hW : HasLaw W γ ν :=
      (measurePreserving_fst (μ:=γ) (ν:=γ)).hasLaw.comp hX
    have hG : HasLaw G γ ν :=
      (measurePreserving_snd (μ:=γ) (ν:=γ)).hasLaw.comp hX
    have hWm := of_std W hW
    have hGm := of_std G hG
    exact ⟨hWm.1,hWm.2,hGm.1,hGm.2.le.trans (le_add_of_nonneg_left (norm_nonneg P))⟩
  · have phy : cfg.task=.physical := by cases h : cfg.task <;> simp_all
    obtain ⟨F,hF,hFS⟩:=VisitGaussianV0704Step44PhysicalPacketProjection.actual C U.family.ready phy
    obtain ⟨M,hM,hML,hMS⟩:=VisitGaussianV0704Step03PhysicalPacket.actual C B bank U.state U.family U.consistent
    let : IsProbabilityMeasure (packetMeasure C k cfg) := by unfold packetMeasure;infer_instance
    have hK := ((MeasurePreserving.id μ).prod hF).hasLaw.comp hSource
    have hA : MeasurePreserving (fun p=>(p.1,M p)) (μ.prod (packetMeasure C k cfg)) (μ.prod γ) :=
      ⟨measurable_fst.prodMk hM,VisitGaussianOffTreeFreshHistory.retain μ _ γ M hM hML⟩
    have hW₀ := ((measurePreserving_snd (μ:=μ) (ν:=γ)).comp hA).hasLaw.comp hK
    have hw : (fun w=>M (ent w,F (project C (k+1) cfg (n w))))=W := by
      funext w
      rw [hFS,hMS]
      rfl
    have hW : HasLaw W γ ν := hw ▸ hW₀
    have hG : G=(fun w=>Gmap C (n w) cfg.path) := by
      funext w
      have h₁ : (U.state (ent w)).cfg.path=cfg.path :=
        congrArg Layout.path (U.family.layout (ent w))
      have ht : (U.state (ent w)).cfg.task=cfg.task :=
        congrArg Layout.task (U.family.layout (ent w))
      have h₂ : (U.state (ent w)).cfg.task=.physical := ht.trans phy
      change toLp 2 (readGain (n w) (U.state (ent w)).cfg)=toLp 2 (n w cfg.path .physical)
      simp only [readGain,h₂,ite_true,h₁]
    have hGm := (VisitGaussianV0704Step26PhysicalInputMoments.cache C P t g₁ g₂).2.2 cfg.path
    rw [hG]
    exact ⟨(of_std W hW).1,(of_std W hW).2,hGm.1,hGm.2⟩

end
end ColdStartV13.VisitGaussianV0704Step45CursorClockMoments
#print axioms ColdStartV13.VisitGaussianV0704Step45CursorClockMoments.actual
