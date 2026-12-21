import ColdStartV13.VisitGaussianV0704NativeMomentCover
import ColdStartV13.VisitGaussianV0704NativeStoreAddress

namespace ColdStartV13.VisitGaussianV0704Step64StoreEnvelope
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.VisitController ColdStartV13.VisitGrid
open ColdStartV13.VisitGaussianOffTreeCompareVisit
open ColdStartV13.VisitGaussianOffTreeHistoryState (Family)
open ColdStartV13.VisitGaussianV0704Step20WeightedIndex ColdStartV13.VisitGaussianV0704Step14CoupledImpulse
open ColdStartV13.VisitGaussianV0704Step31HistoryProduct (entry_measurable)
open ColdStartV13.VisitGaussianV0704Step46ComparisonStateL2 (stored)
open ColdStartV13.VisitGaussianV0704Step62ActualSavedForce (used)
open ColdStartV13.VisitGaussianV0704Step63FiniteActualStore (used_outside)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitRMS (rms)
open MeasureTheory WithLp Finset
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E" => Space d
local notation "μ" => baseMeasure d

abbrev cmp (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (w : Realization d) : State C.p d :=
  (entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j).2.2.cmp

abbrev Store (C : Data d) := Fin C.k × Key C.p
abbrev coord {C : Data d} (a : Store C) : Addr C.p := (a.1.val,a.2)
abbrev CenterSlot (C : Data d) (B : ClockBank d) := Option (I C B × Option (Store C))
abbrev ForceSlot (C : Data d) (B : ClockBank d) := Option (I C B × Store C)

def loadX (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : CenterSlot C B→ℝ
  | none => 0
  | some (j,none) => rms μ (fun w=>center (cmp C B g X P t g₁ g₂ j w))
  | some (j,some a) => rms μ (fun w=>stored (cmp C B g X P t g₁ g₂ j w) (coord a))

def loadQ (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : ForceSlot C B→ℝ
  | none => 0
  | some (j,a) => rms μ (fun w=>used (cmp C B g X P t g₁ g₂ j w) (coord a))

/-- Maxima of the literally allocated finite store, including all
grid nodes of every stored table, even when not visited as a leaf.
Absent entries read zero. The dummy zero makes both maxima exist
without choosing any real occurrence as a designated index. -/
def Xmax (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (loadX C B g X P t g₁ g₂)

def Qmax (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (loadQ C B g X P t g₁ g₂)

theorem X_nonneg (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : 0≤Xmax C B g X P t g₁ g₂ :=
  Finset.le_sup' (loadX C B g X P t g₁ g₂) (Finset.mem_univ none)

theorem Q_nonneg (C : Data d) (B : ClockBank d) (g : Vec d→Vec d)
    (X P : E) (t : ℕ) (g₁ g₂ : ℝ) : 0≤Qmax C B g X P t g₁ g₂ :=
  Finset.le_sup' (loadQ C B g X P t g₁ g₂) (Finset.mem_univ none)

private theorem loaded (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) (j : I C B) (i : Addr C.p) :
    MemLp (fun w=>used (cmp C B g X P t g₁ g₂ j w) i) 2 μ ∧
      rms μ (fun w=>used (cmp C B g X P t g₁ g₂ j w) i)≤
        2*C.a*(rms μ (fun w=>stored (cmp C B g X P t g₁ g₂ j w) i)+Real.sqrt (d:ℝ)) := by
  obtain ⟨k,b,V,hM,_,_,hEq⟩:=VisitGaussianV0704NativeMomentCover.indexed C B bank g hg X P t g₁ g₂
    (VisitGaussianV0704NativeMomentCover.noStamp C B g P t g₁ g₂) j
  let s := fun w : Realization d=>(V.run w).cmp
  let S := fun w=>VisitGaussianV0704Step33MeasuredCursor.actual V.cursor P t g₁ g₂ w
  have e : s=S := funext V.same
  have hEntry := entry_measurable C P t g₁ g₂ V.past
  have hF : Family C b k V.cfg S :=
    ⟨V.cursor.family.ready,fun w=>V.cursor.family.live (VisitGaussianV0704Step31HistoryProduct.entry C P t g₁ g₂ V.past w),
      fun w=>V.cursor.family.layout (VisitGaussianV0704Step31HistoryProduct.entry C P t g₁ g₂ V.past w),
      V.cursor.family.y.comp hEntry,(fun j=>(V.cursor.family.loaded j).comp hEntry),
      (fun j=>(V.cursor.family.force j).comp hEntry)⟩
  have hCons (w : Realization d) : VisitGaussianOffTreeStoredForces.Consistent C (S w) :=
    V.cursor.consistent (VisitGaussianV0704Step31HistoryProduct.entry C P t g₁ g₂ V.past w)
  have hE : cmp C B g X P t g₁ g₂ j=s := by funext w; rw [cmp,hEq w]
  have hMS : VisitGaussianV0704Step46ComparisonStateL2.Moments μ S := by
    rw [←e]
    exact hM.2
  have out := VisitGaussianV0704Step62ActualSavedForce.actual μ C hmode₀ hF hMS hCons i
  rw [hE.trans e]
  exact ⟨out.1,out.2⟩

/-- The exact finite global Q maximum, with no stochastic upper
bound supplied as a premise. The forward affine estimate will
absorb its dependence on the actual center maximum. -/
theorem growth (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ) :
    Qmax C B g X P t g₁ g₂≤2*C.a*(Xmax C B g X P t g₁ g₂+Real.sqrt (d:ℝ)) := by
  change Finset.univ.sup' Finset.univ_nonempty _≤_
  apply Finset.sup'_le
  intro i _
  rcases i with _|⟨j,a⟩
  · change 0≤_
    exact mul_nonneg (mul_nonneg (by norm_num) C.pars.1.le) (add_nonneg (X_nonneg C B g X P t g₁ g₂) (Real.sqrt_nonneg _))
  · have h := (loaded C B bank g hg hmode₀ X P t g₁ g₂ j (coord a)).2
    change rms μ (fun w=>used (cmp C B g X P t g₁ g₂ j w) (coord a))≤_
    have hX : rms μ (fun w=>stored (cmp C B g X P t g₁ g₂ j w) (coord a))≤
        Xmax C B g X P t g₁ g₂ :=
      Finset.le_sup' (loadX C B g X P t g₁ g₂) (Finset.mem_univ (some (j,some a)))
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hX (le_refl (Real.sqrt (d:ℝ)))) (mul_nonneg (by norm_num) C.pars.1.le))

theorem finite_and_max (C : Data d) (B : ClockBank d) (bank : VisitGaussianOffTreeHistoryState.GenuineBank C B)
    (g : Vec d→Vec d) {a : ℝ≥0} (hg : LipschitzWith a (fun y : E=>(toLp 2 (g (ofLp y)) : E)))
    (hmode₀ : ∀ y,C.U 0≤C.U y) (X P : E) (t : ℕ) (g₁ g₂ : ℝ)
    (j : I C B) (i : Addr C.p) :
    MemLp (fun w=>used (cmp C B g X P t g₁ g₂ j w) i) 2 μ ∧
      rms μ (fun w=>used (cmp C B g X P t g₁ g₂ j w) i)≤Qmax C B g X P t g₁ g₂ := by
  refine ⟨(loaded C B bank g hg hmode₀ X P t g₁ g₂ j i).1,?_⟩
  by_cases hi : i.1<C.k
  · let u : Store C := (⟨i.1,hi⟩,i.2)
    exact Finset.le_sup' (loadQ C B g X P t g₁ g₂) (Finset.mem_univ (some (j,u)))
  · have e : (fun w=>used (cmp C B g X P t g₁ g₂ j w) i)=(0 : Realization d→E) := by
      funext w
      exact used_outside C (entryAt C B g (CNoise C P t g₁ g₂ w) X (CRoot C P t g₁ g₂ w) j).2.2.hCmp i (Nat.le_of_not_gt hi)
    rw [e]
    change lpNorm (0 : Realization d→E) 2 μ≤_
    rw [lpNorm_zero]
    exact Q_nonneg C B g X P t g₁ g₂

end
end ColdStartV13.VisitGaussianV0704Step64StoreEnvelope
#print axioms ColdStartV13.VisitGaussianV0704Step64StoreEnvelope.growth
#print axioms ColdStartV13.VisitGaussianV0704Step64StoreEnvelope.finite_and_max
