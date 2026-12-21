import ColdStartV13.VisitGaussianV0704Step34CursorTrace
import ColdStartV13.VisitGaussianNativeCreatorStamp

open private ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout
  from ColdStartV13.VisitGaussianV0704Step34CursorTrace
namespace ColdStartV13.VisitGaussianV0704Step51StableStamps
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitNoisePathTrace ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeLayout ColdStartV13.VisitGaussianOffTreeReferenceMass
open ColdStartV13.VisitGaussianV0704Step14CoupledImpulse ColdStartV13.VisitGaussianV0704Step16PairedTree
open ColdStartV13.VisitGaussianV0704Step34CursorTrace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply WithLp
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "Birth" => ColdStartV13.VisitGaussianNativeCreatorStamp.Birth

def Key {C : Data d} {b k : ℕ} (s : Paired C b k) : List (Option (Birth C.p))×Option (Birth C.p) :=
  (s.stamp.rows,s.stamp.current)

def Stable {C : Data d} {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b k) : Prop :=
  ∀ w w',Key (U.run w)=Key (U.run w')

theorem root (C : Data d) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (i : Clock C.p) :
    Stable (VisitGaussianV0704Step34CursorTrace.root C X P t g₁ g₂ i) :=
  fun _ _=>rfl

private theorem stamp_layout {C : Data d} {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b k) (w : Realization d) : layout (U.run w).stamp.cfg=layout U.cfg := by
  rw [(U.run w).hStamp,←(U.run w).hLayout,ColdStartV13.VisitGaussianV0704Step34CursorTrace.native_layout U w]

private theorem birth_stable {C : Data d} {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    (U : Tracked C P t g₁ g₂ b k) (w w' : Realization d) :
    VisitGaussianNativeCreatorStamp.introduce (U.run w).stamp =
      VisitGaussianNativeCreatorStamp.introduce (U.run w').stamp := by
  have H := (stamp_layout U w).trans (stamp_layout U w').symm
  have hp : (U.run w).stamp.cfg.path=(U.run w').stamp.cfg.path := congrArg Layout.path H
  have hr : (U.run w).stamp.cfg.row.radius=(U.run w').stamp.cfg.row.radius :=
    congrArg (Label.r ∘ Layout.row) H
  have hδ : (U.run w).stamp.cfg.row.speed=(U.run w').stamp.cfg.row.speed :=
    congrArg (Label.δ ∘ Layout.row) H
  exact congrArg₂ VisitGaussianNativeCreatorStamp.Birth.mk hp (congrArg₂ (fun x y : ℝ=>x*y) hr hδ)

/-- Creator identity depends on the original address and formal
geometry, never on the computed center/force value. Coordinates
retained by a reference have the same saved creator key. -/
theorem reference (C : Data d) {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    {U : Tracked C P t g₁ g₂ b (k+1)} (h : Stable U) (j : Ref U.cfg)
    {V : Tracked C P t g₁ g₂ (b+1) k}
    (hV : ∀ w,V.run w=VisitGaussianV0704Step16PairedTree.reference C (U.run w) (selectReference U j w)) :
    Stable V := by
  intro w w'
  have hs (z : Realization d) :
      VisitGaussianNativeCreatorStamp.reference (U.run z).stamp (rowAt U.cfg j).1=some (V.run z).stamp := by
    rw [hV z]
    exact (reference_fields C (U.run z) (selectReference U j z)).2.2
  obtain ⟨hr,hM⟩:=VisitGaussianNativeCreatorStamp.ref_inherits (hs w)
  obtain ⟨hr',hM'⟩:=VisitGaussianNativeCreatorStamp.ref_inherits (hs w')
  have e : (U.run w).stamp.rows=(U.run w').stamp.rows := congrArg Prod.fst (h w w')
  unfold Key
  rw [hr,hr',hM,hM',e]

/-- The actual output introduces the same creator key on all tapes,
and retains the entire already known ordered key array. -/
theorem output (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    {P : E} {t : ℕ} {g₁ g₂ : ℝ} {b k : ℕ}
    {U : Tracked C P t g₁ g₂ b (k+1)} (h : Stable U) (i : Clock C.p)
    {V : Tracked C P t g₁ g₂ (b+1) k}
    (hV : ∀ w,V.run w=VisitGaussianV0704Step16PairedTree.output C B g
      (CNoise C P t g₁ g₂ w) (U.run w) i) : Stable V := by
  intro w w'
  rw [hV w,hV w']
  have e : (U.run w).stamp.rows=(U.run w').stamp.rows := congrArg Prod.fst (h w w')
  let a := VisitGaussianNativeCreatorStamp.introduce (U.run w).stamp
  let b' := VisitGaussianNativeCreatorStamp.introduce (U.run w').stamp
  change ((U.run w).stamp.rows++[some a],some a)=((U.run w').stamp.rows++[some b'],some b')
  have hKey : a=b' := birth_stable U w w'
  rw [e,hKey]

end
end ColdStartV13.VisitGaussianV0704Step51StableStamps
#print axioms ColdStartV13.VisitGaussianV0704Step51StableStamps.reference
#print axioms ColdStartV13.VisitGaussianV0704Step51StableStamps.output
