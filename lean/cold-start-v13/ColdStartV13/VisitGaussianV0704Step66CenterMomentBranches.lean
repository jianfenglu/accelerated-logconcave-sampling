import ColdStartV13.VisitGaussianV0704Step65ReadCreatorForces
import ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches
import ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget
import ColdStartV13.VisitGaussianV0704Step63FiniteActualStore
import ColdStartV13.VisitGaussianV0704NativeOutputHead

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.advance_congr
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
namespace ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit ColdStartV13.VisitGaussianOffTreeCompareRoot
open ColdStartV13.VisitGaussianOffTreeHistoryState (Family)
open ColdStartV13.VisitGaussianOffTreeLive (valid)
open ColdStartV13.VisitGaussianPhysicalBranch ColdStartV13.VisitNoisePathTrace
open ColdStartV13.VisitGaussianOffTreeReferenceMass (Ref rowAt)
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step16PairedTree (reference_fields)
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex
open ColdStartV13.VisitGaussianV0704Step17FixedTrace (Entry)
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct (entry_measurable)
open ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitGaussianV0704Step47TraceMomentBranches (Good)
open ColdStartV13.VisitGaussianV0704Step50StoredCreatorBudget (Bounded mono)
open ColdStartV13.VisitGaussianV0704Step63FiniteActualStore (locate)
open ColdStartV13.VisitGaussianV0704Step64StoreEnvelope (cmp Qmax Q_nonneg)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory WithLp
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

abbrev M (X P : E) : ℝ := 1+‖X‖+‖P‖+Real.sqrt (d:ℝ)

abbrev inc (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  2*M X P+(C.q^31)⁻¹*Qmax C B g X P t g₁ g₂

theorem inc_nonneg (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : 0 ≤ inc C B g X P t g₁ g₂ := by
  exact add_nonneg (by unfold M;positivity)
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg C.frame.q_pos.le _)) (Q_nonneg C B g X P t g₁ g₂))

theorem root (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (i : Clock C.p)
    (hi : i∈rootIndices C.p) :
    Bounded μ (fun w=>initial C .physical X (CRoot C P t g₁ g₂ w) i) (inc C B g X P t g₁ g₂) := by
  let U := VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i
  have hU w : (⟨C.k/2-1,0,U.run w⟩ : Entry C)∈
      forest C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) :=
    List.mem_flatMap.mpr ⟨i,hi,VisitGaussianV0704Step38FixedChildIndex.trace_root
      C B g (CNoise C P t g₁ g₂ w) (C.k/2-1) 0 (U.run w)⟩
  obtain ⟨j,hj⟩:=locate C B g X P t g₁ g₂ U hU
  have hEq w : cmp C B g X P t g₁ g₂ j w=initial C .physical X (CRoot C P t g₁ g₂ w) i :=
    congrArg (fun v : Entry C=>v.2.2.cmp) (hj w)
  have hQ := VisitGaussianV0704Step65ReadCreatorForces.root C B bank g hg hmode₀ X P t g₁ g₂ j i hEq
  have hZ := VisitGaussianV0704Step26PhysicalInputMoments.cache C P t g₁ g₂
  have hM : 0≤M X P := by unfold M;positivity
  have hXZ : ‖X‖+rms μ (CRoot C P t g₁ g₂)≤M X P := by
    change ‖X‖+lpNorm (CRoot C P t g₁ g₂) 2 μ≤1+‖X‖+‖P‖+Real.sqrt (d:ℝ)
    have hZ' : lpNorm (CRoot C P t g₁ g₂) 2 μ ≤ ‖P‖+Real.sqrt (d:ℝ) := hZ.2.1
    linarith only [hZ']
  exact mono (VisitGaussianV0704Step50StoredCreatorBudget.root μ C X (CRoot C P t g₁ g₂)
    hZ.1 i hM (Q_nonneg C B g X P t g₁ g₂) hXZ (fun l=>(hQ l).2)) (by unfold inc;linarith)

theorem reference (C : Data d) {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    {U : Tracked C P t g₁ g₂ b (k+1)} {V : Tracked C P t g₁ g₂ (b+1) k}
    (j : Ref U.cfg)
    (hV : ∀w,V.run w=VisitGaussianV0704Step16PairedTree.reference C (U.run w) (selectReference U j w))
    {K : ℝ} (hU : Bounded μ (fun w=>(U.run w).cmp) K) :
    Bounded μ (fun w=>(V.run w).cmp) K :=
  VisitGaussianV0704Step50StoredCreatorBudget.reference hU (rowAt U.cfg j).1 (fun w=>by
    rw [hV w]
    exact (reference_fields C (U.run w) (selectReference U j w)).2.1)

set_option maxHeartbeats 590000 in
/-- A newly appended table costs at most one genuine output affine
budget. Both reference and physical clocks retain their promised
original marginals; no fresh output noise is drawn by this bound. -/
theorem output (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) {b k : ℕ}
    {U : Tracked C P t g₁ g₂ b (k+1)} {V : Tracked C P t g₁ g₂ (b+1) k}
    (hGood : Good U) (hTask : U.cfg.task≠.decode) (i : Clock C.p)
    (hV : ∀w,V.run w=VisitGaussianV0704Step16PairedTree.output C B g (CNoise C P t g₁ g₂ w) (U.run w) i)
    (hForest : ∀w,(⟨k,b+1,V.run w⟩ : Entry C)∈
      forest C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w))
    {K : ℝ} (hK : 0≤K) (hU : Bounded μ (fun w=>(U.run w).cmp) K) :
    Bounded μ (fun w=>(V.run w).cmp) (K+inc C B g X P t g₁ g₂) := by
  let n := CNoise C P t g₁ g₂
  let s := fun w=>VisitGaussianV0704Step33MeasuredCursor.actual U.cursor P t g₁ g₂ w
  let v := fun w=>step C B (n w) k (s w)
  let en := VisitGaussianV0704Step31HistoryProduct.entry C P t g₁ g₂ U.past
  have hEq : (fun w=>(U.run w).cmp)=s := funext U.same
  have hU' := hU
  rw [hEq] at hU'
  have hM := hGood.2
  rw [hEq] at hM
  have hEntry := entry_measurable C P t g₁ g₂ U.past
  let F : Family C b (k+1) U.cfg s :=
    ⟨U.cursor.family.ready,(fun w=>U.cursor.family.live (en w)),
      (fun w=>U.cursor.family.layout (en w)), U.cursor.family.y.comp hEntry,
      (fun j=>(U.cursor.family.loaded j).comp hEntry),
      (fun j=>(U.cursor.family.force j).comp hEntry)⟩
  have hW := VisitGaussianV0704Step45CursorClockMoments.actual C B bank U.cursor hTask P t g₁ g₂
  have hNoise : rms μ (fun w=>(v w).W)+rms μ (fun w=>(v w).G)≤2*M X P := by
    change lpNorm (fun w=>(v w).W) 2 μ+lpNorm (fun w=>(v w).G) 2 μ≤_
    rw [hW.2.1]
    unfold M
    linarith [hW.2.2.2,norm_nonneg X,norm_nonneg P]
  obtain ⟨j,hJ⟩:=locate C B g X P t g₁ g₂ V hForest
  have h' (w : Realization d) : advance C (s w) (valid C (F.live w)) (v w) i=(V.run w).cmp := by
    rw [hV w]
    exact ColdStartV13.VisitGaussianV0704Step34CursorTrace.advance_congr
      (C:=C) (B:=B) (n:=n w) k (U.same w).symm _ _ i
  have hA (w : Realization d) : cmp C B g X P t g₁ g₂ j w=
      advance C (s w) (valid C (F.live w)) (v w) i := by
    rw [VisitGaussianV0704Step64StoreEnvelope.cmp,hJ w,h' w]
  have hForce := VisitGaussianV0704Step65ReadCreatorForces.output C B bank g hg hmode₀
    X P t g₁ g₂ j i F v (fun _=>rfl) hA
  have HH := VisitGaussianV0704Step50StoredCreatorBudget.output μ C F hM v hW.1 hW.2.2.1
    (fun _=>rfl) i hK (by unfold M;positivity) (Q_nonneg C B g X P t g₁ g₂)
    hU' hNoise (fun l=>(hForce l).2)
  have hEq' : (fun w=>advance C (s w) (valid C (F.live w)) (v w) i)=(fun w=>(V.run w).cmp) :=
    funext h'
  rw [hEq'] at HH
  simpa only [inc,add_assoc] using HH

end
end ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches
#print axioms ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches.root
#print axioms ColdStartV13.VisitGaussianV0704Step66CenterMomentBranches.output
