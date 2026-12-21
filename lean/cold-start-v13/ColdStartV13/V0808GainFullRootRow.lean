import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainPhysicalRootFibre
import ColdStartV13.V0808GainPhysicalTrace
import ColdStartV13.V0808GainFullRowPay
import ColdStartV13.VisitStackOriginalInitialCurvatureBank
import ColdStartV13.VisitStackWholeNativeW
import ColdStartV13.VisitStackDiscreteCurvatureUnique
import ColdStartV13.VisitStackNativeReadAddress
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical
import ColdStartV13.VisitStackScheduledRoutedBudget

/-! The nonmixed gain term at a root-only ray does not need the
full terminal preshear, and its continuous controller need not be
positive. Use the original realized B_c fibre at arbitrary c. -/
namespace ColdStartV13.V0808GainFullRootRow
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeTraceReinsertion
open ColdStartV13.VisitTriangularTrace
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size slot not_spare)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackNativeReadAddress (routed_eq)
open ColdStartV13.VisitStackPhysicalJetField (nativeRead smooth_mono)
open ColdStartV13.VisitNativeChronologicalBridge (selectArray select_pair)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.V0808GainPhysicalWCoeff (firstC)
open ColdStartV13.VisitStackArrayRows (fromRows)
open ColdStartV13.VisitStackScalarColumn (colArray)
open ColdStartV13.VisitStackFlatRows (flatten)
open ColdStartV13.VisitStackAuxiliaryFixedLengthObservedLaw (take)
open ColdStartV13.VisitStackAuxiliaryFixedLengthOmegaWPhysical (displacement)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (read_keep_root)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout rootRayIndex)
open ColdStartV13.VisitFiniteRayEnvelope (forceRay)
open ColdStartV13.ComparisonTableTree (radius rootRadius)
open ColdStartV13.ComparisonTableTree.Frame (physicalCenter physicalForce)
open ColdStartV13.ClockScheduledPathRenderer (initialB initialWeight initialWeight_scaled initial_at_node)
open ColdStartV13.VisitController (rootCoeff)
open ColdStartV13.VisitInitialMarkedReadWeights (identityReads)
open ColdStartV13.ComparisonPhysicalDraws (readBlock comparisonZ)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total reads)
open ColdStartV13.ClockScheduledTableAddresses (Root)
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le)
open ColdStartV13.VisitCoefficientSplitArray (keep)
open ColdStartV13.GibbsCurvature ColdStartV13.ScheduledComparisonLaw
open scoped ContDiff ENNReal BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The endpoint's *original* initial momentum port and its derivative on the original inputs. The budget is kept before the common physical-row sum. -/
theorem actual (C : Data d) (H : C.H=h+1) {t : ℝ} (ht : t∈Icc (0:ℝ) (1/2)) (u : C.ClockChoice) :
    let S := State d (M C.p h)
    let Y := ArraySpace (Total C.p C.H+1) d
    let k := slot (p:=C.p) (h:=h) none
    ∃ (E : S≃S), Differentiable ℝ E ∧
      (∀ y : S, rootReadout C.frame 0 0 1 (draw 0 0 (pack C.p h d y))=
        y.1+(1/2:ℝ) • peek k (E y)) ∧
      ∀ (x z : X) (y : Y) (v : Fin (M C.p h)→ℝ), (∑j,(v j)^2≤4) →
        ENNReal.ofReal (‖displacement E v (take H (x,y)) z‖^2)≤
          ENNReal.ofReal (4*firstC C.q C.a 0*((0:ℝ)+1))*
            weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x k y z)) := by
  intro S Y k
  let τ : ℝ := 1/2
  have hτ : τ∈Icc (0:ℝ) (1/2) := by constructor <;> norm_num [τ]
  have hA : 90≤C.A := by have := C.hA;omega
  let μ := gibbs (scaledPotential C.U C.a)
  obtain ⟨b,e,hReal,hFib,hSmooth,hWeight,hMixed,heD,heI,he,hRead⟩ :=
    V0808GainPhysicalRootFibre.actual (depth:=h) hA C.k16 rfl C.cut
      C.hk C.hsc C.hU C.hlip C.x₀ C.hmode τ hτ
  let P : Program X 0 := .root τ b
  let s : Slots (M C.p h) 0 := .root k
  let hs : s.rows.Nodup := List.nodup_singleton _
  let E : S≃S := VisitNativeTraceReinsertion.chart s hs e
  have hJets := VisitTraceExtension.parallelChart_jets
    (s.pack (d:=d)) s.fill (pack_fill s hs) e heD heI
  have hPacked (y : S) : s.pack (E y)=e (s.pack y) := read_write s hs y (e (s.pack y))
  have hcap := (VisitStackScheduledRoutedBudget.actual_budget hA C.k16 rfl C.cut (by omega : 0≤C.k)).1
  obtain ⟨Q,hQ,hFirst⟩ :=
    VisitStackWholeNativeW.all_rows hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip
      C.x₀ C.hmode .root P (smooth_mono (by norm_num) P hSmooth) hReal trivial hWeight hMixed hcap
  obtain ⟨Q₀,hQ₀,hNonneg,_⟩ := VisitStackPureGlobalFirst.native_first hA C.k16 rfl C.cut C.hk C.hU C.hsc C.hlip
    C.x₀ C.hmode .root P (smooth_mono (by norm_num) P hSmooth) hReal
  have hEqQ := discreteH_unique C.frame μ hQ₀ hQ
  subst Q₀
  have hCanon : DiscreteH C.frame μ .root (fun a z=>initialGram C.frame μ a z z) := .root
  refine ⟨E,hJets.1.differentiable (by norm_num),?_,?_⟩
  · intro y
    let z := draw 0 0 (pack C.p h d y)
    have hz : comparisonZ 0 0 z=(s.pack y).2 :=
      congrArg (fun a : B C.p h d=>a.1.2) (realized 0 0 (pack C.p h d y))
    have hraw := hRead 0 0 z
    change rootReadout C.frame 0 0 (2*τ) z=y.1+τ • (e (y.1,comparisonZ 0 0 z)).2 at hraw
    rw [show 2*τ=1 by norm_num [τ],hz] at hraw
    have hy := congrArg (fun a : Tape X 0=>a.2) (hPacked y)
    change peek k (E y)=(e (s.pack y)).2 at hy
    rw [hy]; exact hraw
  · intro x z y v hv
    let raw := take H (x,y)
    let T := fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row C t u x a y z)
    let W := displacement E v raw z
    let zz := draw 0 0 (pack C.p h d raw)
    have hB : initialGram C.frame μ (zz.1.1,comparisonZ 0 0 zz) z z =
        ∑ i : Root C.p,VisitCoefficientRetainedRows.row C t u x (VisitCoefficientSourceAddresses.root C i) y z :=
      VisitStackOriginalInitialCurvatureBank.actual C H t u 0 0 x z y
    have hz : comparisonZ 0 0 zz=(s.pack raw).2 :=
      congrArg (fun a : B C.p h d=>a.1.2) (realized 0 0 (pack C.p h d raw))
    have hSelect := congrArg (fun a : X×X=>a.2) (select_pair s raw.1 raw.2)
    change (s.pack raw).2=selectArray s raw.2 at hSelect
    have hN : nativeRead .root P (raw.1,selectArray s raw.2)=(zz.1.1,comparisonZ 0 0 zz) := by
      rw [routed_eq]
      change (raw.1,selectArray s raw.2)=(zz.1.1,comparisonZ 0 0 zz)
      exact Prod.ext rfl (hSelect.symm.trans hz.symm)
    have hBank : ENNReal.ofReal (Q (nativeRead .root P (raw.1,selectArray s raw.2)) z)≤weighted t T := by
      rw [hN,discreteH_unique C.frame μ hQ hCanon]
      change ENNReal.ofReal (initialGram C.frame μ (zz.1.1,comparisonZ 0 0 zz) z z)≤weighted t T
      rw [hB,ENNReal.ofReal_sum_of_nonneg (fun a _=>VisitCoefficientRetainedRows.nonneg C ht u _ _ _ _)]
      exact root_le C t T
    let v₀ := fromRows (fun j=>v (VisitNativeChronologicalBridge.label s j))
    let A := Q (nativeRead .root P (raw.1,selectArray s raw.2)) z
    have hF : 0≤firstC C.q C.a 0 := by unfold firstC; have := C.pars.1; positivity
    have hn : 0≤A := hNonneg _ _
    have hRaw := hFirst raw.1 (selectArray s raw.2) z v₀
    change ‖flatten (d:=d) (VisitStackPhysicalJetField.liftField P (colArray v₀ z)
      (raw.1,selectArray s raw.2))‖^2≤firstC C.q C.a 0*‖v₀‖^2*A at hRaw
    have hW : ‖W‖^2≤firstC C.q C.a 0*(∑j,(v j)^2)*A :=
      (V0808GainPhysicalTrace.norm_eq s hs P e he heD heI raw v z).trans_le
        (hRaw.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (V0808GainPhysicalTrace.restrict_sq s v) hF) hn))
    have hBank₀ : ENNReal.ofReal A≤(((0+1:ℕ)):ℝ≥0∞)*weighted t T := by
      simpa only [Nat.zero_add,Nat.cast_one,one_mul] using hBank
    have hp := V0808GainFullRowPay.pre (n:=0) C.pars.1.le
      (Finset.sum_nonneg (fun j _=>sq_nonneg (v j))) hv (weighted t T) hW hBank₀
    change ENNReal.ofReal (‖W‖^2)≤
      ENNReal.ofReal (4*firstC C.q C.a 0*((0:ℝ)+1))*weighted t T
    simpa only [Nat.cast_zero] using hp


#print axioms actual
#assert_standard_axioms ColdStartV13.V0808GainFullRootRow.actual
end
end ColdStartV13.V0808GainFullRootRow
