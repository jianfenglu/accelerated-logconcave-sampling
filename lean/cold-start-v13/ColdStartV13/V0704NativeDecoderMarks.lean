import ColdStartV13.V0704UnconditionedProjection
import ColdStartV13.VisitGaussianV0704ConditionedTape
import ColdStartV13.VisitGaussianV0704Step10PhysicalLaw

open private ColdStartV13.VisitGaussianV0704Step10PhysicalLaw.group_whole from
  ColdStartV13.VisitGaussianV0704Step10PhysicalLaw

/-! The unconditioned original analysis run carries the whole physical mark
table and the prepared cache with their joint product law. In particular, a
dependent mark computed from auxiliary subtrees is not postulated independent.
The same chronological replay is selected BEFORE the momentum is varied. -/
namespace ColdStartV13.V0704NativeDecoderMarks
open ClockScheduledHstarPrice VisitController VisitArrayConditioning VisitRankOneGaussian
open VisitGaussianSupply VisitGaussianOffTreeCompareVisit VisitGaussianPhysicalBranch
open VisitGaussianOffTreeHistoryState (GenuineBank)
open VisitGaussianV0704Step03PhysicalPacket VisitGaussianV0704Step06JointCache
open VisitGaussianV0704Step07PacketProduct VisitGaussianV0704Step09Chronology
open VisitGaussianV0704Step10PhysicalLaw (count_pos fromPacket)
open VisitGaussianV0704Step14CoupledImpulse (CArray CNoise CRoot)
open VisitGaussianPhysicalLabels VisitGaussianPhysicalPrefixReplay
open VisitGaussianPhysicalFiniteMarks VisitProjectionWeights
open MeasureTheory ProbabilityTheory WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Ω" => E×Realization d
local notation "γ" => stdGaussian E
local notation "μ" => Measure.prod γ (baseMeasure d)

def marked (C : Data d) (B : ClockBank d) (x : E) (t : ℕ) (g₁ g₂ : ℝ) (w : Ω) :
    A C×(I C→E) := (CArray C w.1 t g₁ g₂ w.2,
      fun i=>Wmap C B (CNoise C w.1 t g₁ g₂ w.2) x (CRoot C w.1 t g₁ g₂ w.2)
        (addr (nodeAt C i)))

private theorem packet_measurable (C : Data d) (t : ℕ) :
    Measurable (fun w : Realization d=>fun i : I C=>readPacket C (rankAt C i) (cfgAt C i)
      ((source w).step C.p t).fresh) := by
  have hV (a : List (Edge C.p)) (r : NoiseRole) :
      Measurable (fun w : Realization d=>(toLp 2 (((source w).step C.p t).fresh a r) : E)) :=
    (WithLp.measurable_toLp 2 (Vec d)).comp
      (measurable_pi_iff.mpr fun _=>measurable_pi_apply _)
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_pi_iff.mpr fun j=>measurable_pi_iff.mpr fun a=>hV _ _).prodMk (hV _ _)

theorem measurable_marked (C : Data d) (B : ClockBank d) (hB : GenuineBank C B) (x : E)
    (t : ℕ) (g₁ g₂ : ℝ) : Measurable (marked C B x t g₁ g₂) := by
  let hN := count_pos C
  obtain ⟨M⟩ := VisitGaussianV0704Step09Chronology.actual C B hB x hN
  let F := fun q : A C×ForestPacket C=>replay M.mark (count C) (fromPacket C hN (count C) q.1 q.2)
  have hF : Measurable F := (replay_measurable M.mark M.measurable_mark _).comp
    (ColdStartV13.VisitGaussianV0704Step10PhysicalLaw.group_whole C hN (stdGaussian (A C))).measurable
  let G := fun w : Ω=>(CArray C w.1 t g₁ g₂ w.2,fun i : I C=>
    readPacket C (rankAt C i) (cfgAt C i) ((source w.2).step C.p t).fresh)
  let J := lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  have hIndex : Measurable (indexedArray (d:=d) C.p t (actualCount C.p (C.k/2))) := by
    have hR : Measurable (fun (w : Realization d) (a : Fin (actualCount C.p (C.k/2))×Fin d)=>
        ((source w).step C.p t).base a.1.val a.2) :=
      measurable_pi_iff.mpr (fun _=>measurable_pi_apply _)
    have hA : Measurable (toLp 2 : (Fin (actualCount C.p (C.k/2))×Fin d→ℝ)→A C) := by fun_prop
    exact hA.comp hR
  have hjoint : Measurable (fun w : Ω=>CArray C w.1 t g₁ g₂ w.2) := by
    let T := fun q : E×A C=>replaceProjection J q.1 q.2
    have hT : Measurable T := by unfold T replaceProjection;fun_prop
    exact hT.comp (measurable_fst.prodMk (hIndex.comp measurable_snd))
  have hG : Measurable G := hjoint.prodMk ((packet_measurable C t).comp measurable_snd)
  have heq : F ∘ G=marked C B x t g₁ g₂ := by
    funext w
    have h := VisitGaussianV0704Step10PhysicalLaw.native_prefix C B x hN M
      (CArray C w.1 t g₁ g₂ w.2) ((source w.2).step C.p t).fresh (count C) le_rfl
    exact Prod.ext h.1 (funext h.2)
  rw [←heq]
  exact hF.comp hG

theorem joint_law (C : Data d) (B : ClockBank d) (hB : GenuineBank C B) (x : E)
    (t : ℕ) (g₁ g₂ : ℝ) :
    HasLaw (marked C B x t g₁ g₂) ((stdGaussian (A C)).prod (Measure.pi (fun _ : I C=>γ))) μ := by
  let J := lift (d:=d) (actualDirection C.p (C.k/2) g₁ g₂)
  apply V0704UnconditionedProjection.actual J
    (lift_isometry _ (actualDirection_unit_sum C.p1 _ g₁ g₂)) (baseMeasure d) _
    (marked C B x t g₁ g₂) (measurable_marked C B hB x t g₁ g₂)
  intro P
  have h := VisitGaussianV0704Step10PhysicalLaw.actual C B hB x t g₁ g₂ (ofLp P)
  change HasLaw (fun w=>marked C B x t g₁ g₂ (P,w))
    (((stdGaussian (A C)).map (replaceProjection J (toLp 2 (ofLp P)))).prod
      (Measure.pi (fun _ : I C=>γ))) (baseMeasure d) at h
  rw [WithLp.toLp_ofLp] at h
  exact h

end
end ColdStartV13.V0704NativeDecoderMarks
#print axioms ColdStartV13.V0704NativeDecoderMarks.joint_law
