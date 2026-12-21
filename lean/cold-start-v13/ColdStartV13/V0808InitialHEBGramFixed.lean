import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitStackPureInitialRowPrice
import ColdStartV13.V0808InitialNativePhysicalGeometry
import ColdStartV13.VisitCoefficientScheduledBank

/-! Same-law payment for the initial Gram part of the augmented
curvature. The native table bill contains the true score column at
index none and the nonnegative Q columns; discard the latter without
changing the retained array, precision, or original root centers. -/
namespace ColdStartV13.V0808InitialHEBGramFixed
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.OuterTableColumns (bracketMeasure)
open ColdStartV13.ClockScheduledTableAddresses (Root Discrete)
open ColdStartV13.VisitCoefficientScheduledBank (per_row)
open scoped ENNReal
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientSourceBochner (axis)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientJointFramePrice (column)
open ColdStartV13.VisitCoefficientInitialMaterial (initialT states)
open ColdStartV13.VisitCoefficientConcreteInitial (energy energy_nonneg)
open ColdStartV13.VisitCoefficientActiveBudget (initial)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram initialGram_read)
open ColdStartV13.V0808InitialNativePrior (prior)
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitRetainedArrayBayes (sourceRetainedJoint)
open ColdStartV13.ImplicitRowBlockLift (projectBlock)
open ColdStartV13.VisitTerminalSourceTable (rowCost)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open ColdStartV13.VisitCoefficientJointHessianPrice (gain)
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

theorem form (C : Data d) (x : X) (y : ArraySpace (Total C.p C.H+1) d) (v : X) :
    initialGram C.frame (prior C) (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v =
      energy C (initialT C.p C.H d x y) v := by
  obtain ⟨hx,hy⟩ := states C.p C.H d x y
  simp only [initialGram_read,energy,hx,hy,prior]

theorem fixed (C : Data d) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) (1/2)) (u : C.ClockChoice)
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X) (ζ : Reduction C.p C.H)
    {s p : ℝ} (hs : s∈Set.Icc (0:ℝ) (1/16)) (hp : 10≤p) :
    let β := gain p
    let e := full β (retained C.p C.H ζ s)
    let law := (sourceRetainedJoint μ (axis β e) β).fst
    (∫⁻ y, let v := z μ β (normalizedRead β e y)
      ENNReal.ofReal (initialGram C.frame (prior C)
        (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v) ∂law) ≤
      ∑ k,rowCost C t u μ x ζ s p (root C k) := by
  intro β e law
  let W := fun y : ArraySpace (Total C.p C.H+1) d=>∑ k : Option (Fin (Module.finrank ℝ X)),
    energy C (initialT C.p C.H d x y) (column μ β (normalizedRead β e y) k)
  have hW : (∫⁻ y,ENNReal.ofReal (W y) ∂law) =
      ∑ k,rowCost C t u μ x ζ s p (root C k) :=
    (initial C ht u μ x ζ hs hp).2.2
  rw [←hW]
  apply lintegral_mono
  intro y
  let v := z μ β (normalizedRead β e y)
  change ENNReal.ofReal (initialGram C.frame (prior C)
    (x,readBlock ((0:Fin (Total C.p C.H)).castSucc) y) v v)≤ENNReal.ofReal (W y)
  rw [form]
  apply ENNReal.ofReal_le_ofReal
  change energy C (initialT C.p C.H d x y) (column μ β (normalizedRead β e y) none)≤W y
  exact Finset.single_le_sum (fun k _=>energy_nonneg C (initialT C.p C.H d x y)
    (column μ β (normalizedRead β e y) k)) (Finset.mem_univ (none : Option (Fin (Module.finrank ℝ X))))

/-- Measurable root-address table on the literal (s,X,p) carrier.
Off-support clipping vanishes on the true sampled and survival measures. -/
def clip (s : ℝ) : ℝ := max 0 (min s (1/16))

def rootBill (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] (s : ℝ) :=
  ∑ i : Root C.p,∫⁻ x,∫⁻ p,
    rowCost C 0 u (Λ.condKernel x) x ζ (clip s) (max 10 p) (root C i)
      ∂bracketMeasure C.L ∂Λ.fst

theorem table (C : Data d) (u : C.ClockChoice) (ζ : Reduction C.p C.H)
    (Λ : Measure (X×X)) [IsProbabilityMeasure Λ] {s : ℝ} (hs : s∈Set.Icc (0:ℝ) (1/16)) :
    rootBill C u ζ Λ s≤∑ j : Discrete C.p C.H, C.bank (t:=0) (by norm_num) u Λ ζ (some j) s := by
  classical
  have hs' : clip s=s := by unfold clip; rw [min_eq_left hs.2,max_eq_right hs.1]
  have ht : (0:ℝ)∈Set.Icc 0 (1/2) := by norm_num
  let f := fun j : Discrete C.p C.H=>C.bank ht u Λ ζ (some j) s
  let j : Root C.p ↪ Discrete C.p C.H :=
    ⟨fun i=>some (i,none),fun _ _ h=>congrArg Prod.fst (Option.some.inj h)⟩
  calc
    _ ≤ ∑ i,f (j i) := by
      unfold rootBill
      apply Finset.sum_le_sum
      intro i _
      rw [hs']
      exact per_row C ht u Λ ζ s hs (root C i)
    _ = ∑ i ∈ (Finset.univ.map j), f i := (Finset.sum_map Finset.univ j f).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end
end ColdStartV13.V0808InitialHEBGramFixed

#assert_standard_axioms ColdStartV13.V0808InitialHEBGramFixed.fixed
#assert_standard_axioms ColdStartV13.V0808InitialHEBGramFixed.table
#print axioms ColdStartV13.V0808InitialHEBGramFixed.fixed
#print axioms ColdStartV13.V0808InitialHEBGramFixed.table
