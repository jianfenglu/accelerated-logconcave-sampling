import ColdStartV13.VisitMeanForceDiscreteReadback
import ColdStartV13.VisitMeanForceLeafBankAddress
import ColdStartV13.VisitCoefficientRetainedRows

/-! Original ancestral and terminal physical Hessian readback
into a single actual scheduled table. Only nonnegative rows are
overcounted, by at most the number of ancestral groups. -/
namespace ColdStartV13.VisitMeanForceTablePointPrice
open Finset Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitGrid ColdStartV13.VisitController
open ColdStartV13.ComparisonTableTree ColdStartV13.ClockScheduledPathWords
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledPathRenderer ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientSourceAddresses
open ColdStartV13.VisitCoefficientFreshPhysicalCenter (center)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.VisitMeanForceDiscreteReadback ColdStartV13.VisitInitialFejerSupport
open ColdStartV13.VisitActualPathHessianPrice ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def allRows (C : Data d) (t : ℝ) (u : C.ClockChoice) (x : X)
    (y : ArraySpace (Total C.p C.H+1) d) (z : X) : ℝ :=
  ∑ j : Discrete C.p C.H, VisitCoefficientRetainedRows.row C t u x (some j) y z

theorem subRows {A B : Type*} [Fintype A] [Fintype B] (g : A→B)
    (hg : Function.Injective g) (f : B→ℝ) (hf : ∀ b,0≤f b) :
    (∑ a,f (g a)) ≤ ∑ b,f b := by
  classical
  calc
    _ = ∑b ∈ Finset.univ.image g, f b := (Finset.sum_image hg.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _=>hf b)

theorem root_group (C : Data d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (z : X) :
    tapeGram C.frame (gibbs (scaledPotential C.U C.a)) i x y z [] ≤ allRows C t u x y z := by
  let addr : Root C.p → Discrete C.p C.H := fun j => some (j,none)
  have hAddr : Function.Injective addr := by intro a b h; exact congrArg Prod.fst (Option.some.inj h)
  have hRoot :
      tapeGram C.frame (gibbs (scaledPotential C.U C.a)) i x y z [] =
        ∑ j : Root C.p,VisitCoefficientRetainedRows.row C t u x (some (addr j)) y z := by
    have haddr (j : Root C.p) : (some (addr j) : C.Idx) = root C j := rfl
    simp only [tapeGram,haddr,root_row]
    change (∑ j ∈ activeRoots C.p,smoothHessian (gibbs (scaledPotential C.U C.a))
      (rootRadius C.p j) (C.frame.rootSolve x (readBlock 0 y) j) z z) =
      ∑ j : Root C.p,smoothHessian (gibbs (scaledPotential C.U C.a))
      (rootRadius C.p j.val) (C.frame.rootSolve x (readBlock 0 y) j.val) z z
    apply Finset.sum_subtype (activeRoots C.p)
    intro j
    simp [activeRoots]
  rw [hRoot]
  exact subRows addr hAddr _ (fun j => VisitCoefficientRetainedRows.nonneg C ht u x (some j) y z)

theorem parent_group (C : Data d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (l : List (Clock C.p)) (hl : l.length < C.H-1)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (z : X) :
    atParent C.frame (gibbs (scaledPotential C.U C.a)) i l x y z ≤ allRows C t u x y z := by
  let a : Prefix C.p C.H := ⟨⟨l.length,hl⟩,l.get⟩
  let addr : Cube C.p → Discrete C.p C.H := fun k => some (i,some (a,some (some k)))
  have hAddr : Function.Injective addr := by intro w w' hw; simpa only [addr,Option.some.injEq,Prod.mk.injEq,true_and] using hw
  have hL : List.ofFn a.2 = l := List.ofFn_get l
  have hRows :
      atParent C.frame (gibbs (scaledPotential C.U C.a)) i l x y z =
        ∑ j : Cube C.p,VisitCoefficientRetainedRows.row C t u x (some (addr j)) y z := by
    apply Finset.sum_congr rfl
    intro j _
    have hR := (grid_at C t u i a j x (keep y)).1
    have hread := (grid_at C t u i a j x (keep y)).2
    simp only [hL] at hR hread
    unfold VisitCoefficientRetainedRows.row
    change _ = smoothHessian _ (pathRadius (C.w t u (grid C i a j)).d)
      (pathRead x (C.w t u (grid C i a j)).d (C.obs t u (grid C i a j) x) (keep y)) z z
    rw [hR,hread]
  rw [hRows]
  exact subRows addr hAddr _ (fun j => VisitCoefficientRetainedRows.nonneg C ht u x (some j) y z)

theorem ancestral (C : Data d) {t : ℝ} (ht : t ∈ Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (i : Root C.p) (l : List (Clock C.p)) (hl : l.length ≤ C.H-1)
    (x : X) (y : ArraySpace (Total C.p C.H+1) d) (z : X) :
    tapeGram C.frame (gibbs (scaledPotential C.U C.a)) i x y z l ≤
      ((l.length:ℝ)+1)*allRows C t u x y z := by
  induction l with
  | nil =>
    simpa only [List.length_nil,Nat.cast_zero,zero_add,one_mul] using root_group C ht u i x y z
  | cons j l ih =>
    have hn : l.length < C.H-1 := by simpa only [List.length_cons,Nat.succ_le_iff] using hl
    calc
      _ ≤ ((l.length:ℝ)+1)*allRows C t u x y z + allRows C t u x y z :=
        add_le_add (ih hn.le) (parent_group C ht u i l hn x y z)
      _ = _ := by simp only [List.length_cons,Nat.cast_succ,add_mul,one_mul]

theorem terminal_address (C : Data d) (i : Root C.p) (l : List (Clock C.p))
    (hl : l.length ≤ C.H-1) :
    ∃ u : C.ClockChoice, ∃ j : Discrete C.p C.H, ∀ t x (y : ArraySpace (Total C.p C.H+1) d) z,
      smoothHessian (gibbs (scaledPotential C.U C.a)) (radius C.q i.val l)
        (center C.frame x i.val l y) z z = VisitCoefficientRetainedRows.row C t u x (some j) y z := by
  obtain ⟨u,j,h⟩ := VisitMeanForceLeafBankAddress.actual C.q C.L C.frame (reads C.p C.H d) C.p1 i l hl
  refine ⟨u,j,fun t x y z => ?_⟩
  have hr := radius_bounds C.frame.q_pos C.frame.q_ceil i.val l
  have hR : pathRadius (C.w t u (some j)).d=radius C.q i.val l := by
    change Real.sqrt (rem (ClockScheduledPathWords.row (E:=X) (Y:=C.Y) C.q C.L t (fun i a=>(u i a:ℝ)) (some j)))=_
    rw [(h t).2, Real.sqrt_sq hr.1.le]
  have hRead := (native_read C t u (some j) x (keep y)).trans ((h t).1 (x,keep y))
  rw [VisitCoefficientRetainedRows.row,hR,hRead]
  rfl

end
end ColdStartV13.VisitMeanForceTablePointPrice
#print axioms ColdStartV13.VisitMeanForceTablePointPrice.ancestral
#print axioms ColdStartV13.VisitMeanForceTablePointPrice.terminal_address
