import ColdStartV13.VisitStackWholeTreeFirstTestedRow
import ColdStartV13.VisitStackOriginalInitialCurvatureBank
import ColdStartV13.VisitStackNativeReadAddress
import ColdStartV13.VisitStackWholeTreeRootPhysicalRow
import ColdStartV13.VisitCoefficientTableSelection

namespace ColdStartV13.VisitStackWholeTreePhysicalWRootTable
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock comparisonZ Input)
open ColdStartV13.VisitGrid
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitNativeTraceRead
open ColdStartV13.VisitStackAuxiliaryFullLabels (M slot)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalFullArrayPack (native pack)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
open ColdStartV13.VisitNativeChronologicalBridge (dArray selectPair selectArray select_pair)
open ColdStartV13.VisitStackScaledPath (Program)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono nativeRead)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackWholeTreeFirstTestedRow (firstC)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn (Total)
open ColdStartV13.VisitCoefficientSourceAddresses (root)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.VisitCoefficientTableSelection (root_le)
open ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- The original initial output slot of the W field is tested at
the literal kept raw point and paid by the same retained table's
discrete root entries. The proof uses the actual continuous root
program and not an independent root observation. -/
theorem actual (D : Data d) (height : D.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (choice : D.ClockChoice) (g₁ g₂ : ℝ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (E₀ : B D.p h d≃B D.p h d) (C : State d (M D.p h)≃State d (M D.p h))
    (hC : C=native (E₀.trans (shearPack (1/2))))
    (hE : Differentiable ℝ (native E₀))
    (hY : ∀y,(C y).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d y)))
    (hZ : ∀y,(C y).1=y.1+(1/2:ℝ) • peek (slot (p:=D.p) (h:=h) none) (C y))
    (x z : X) (y : ArraySpace (Total D.p D.H+1) d) (b₀ : Fin (M D.p h)→ℝ) :
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let k := slot (p:=D.p) (h:=h) none
    let G := weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z))
    ENNReal.ofReal (‖readBlock k (dArray (native E₀) raw (lift b₀ z)-lift b₀ z)‖^2)≤
      ENNReal.ofReal (firstC D.q D.a 0*(∑a,(b₀ a)^2))*G := by
  intro y' raw k G
  have hA : 90≤D.A := by have h := D.hA; omega
  obtain ⟨b,e,_,hReal,hFib,hSmooth,hWeight,_,hMixed,_,heD,heI,he,hRead⟩ :=
    VisitStackOriginalInitialGeometry.actual (A:=D.A) (K:=D.k) (s:=D.s) (depth:=h)
      hA D.k16 rfl D.cut D.hk D.hsc
      D.hU D.hlip D.x₀ D.hmode (1/2) ⟨by norm_num,le_rfl⟩ ν
  let P : Program X 0 := .root (1/2) b
  let r : Slots (M D.p h) 0 := .root k
  let hr : r.rows.Nodup := List.nodup_singleton _
  let μ := gibbs (scaledPotential D.U D.a)
  have hInit (w : Input D.p (h+1) d) : rootReadout D.frame g₁ g₂ 1 w=
      w.1.1+(1/2:ℝ) • (e (w.1.1,comparisonZ g₁ g₂ w)).2 := by
    have hAt : rootReadout D.frame g₁ g₂ (2*(1/2:ℝ)) w=
        w.1.1+(1/2:ℝ) • (e (w.1.1,comparisonZ g₁ g₂ w)).2 := hRead g₁ g₂ w
    have ht₁ : (1:ℝ)=2*(1/2:ℝ) := by norm_num
    exact (congrArg (fun c : ℝ=>rootReadout D.frame g₁ g₂ c w) ht₁).trans hAt
  have hRow (w : State d (M D.p h)) : readBlock k (native E₀ w).2=readBlock k (fitted r hr e w).2 :=
    VisitStackWholeTreeSlotCharts.root D.frame g₁ g₂ E₀ C hC hY hZ e hInit w
  have hcap := (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut (by omega : 0≤D.k)).1
  obtain ⟨H,hH,_,hFirst⟩ := VisitStackWholeTreeFirstTestedRow.actual hA D.k16 rfl D.cut
    D.hk D.hsc D.hU D.hlip D.x₀ D.hmode .root P (smooth_mono (by norm_num) P hSmooth)
    hReal hFib trivial hWeight hMixed hcap r hr e he heD heI (native E₀) hE k hRow
  let w := draw g₁ g₂ (pack D.p h d raw)
  have hRaw : source g₁ g₂ w=pack D.p h d raw := realized g₁ g₂ _
  have hw : comparisonZ g₁ g₂ w=(r.pack raw).2 := congrArg (fun a : B D.p h d=>a.1.2) hRaw
  have hq := congrArg (fun v : X×X=>v.2) (select_pair r raw.1 raw.2)
  change (r.pack raw).2=selectArray r raw.2 at hq
  have hRead' : nativeRead .root P (raw.1,selectArray r raw.2)=(w.1.1,comparisonZ g₁ g₂ w) := by
    have hq' : (r.pack raw).2=(selectArray r raw.2 : X) := hq
    have hz : (selectArray r raw.2 : X)=comparisonZ g₁ g₂ w := hq'.symm.trans hw.symm
    have hPair : (raw.1,(selectArray r raw.2 : X))=(w.1.1,comparisonZ g₁ g₂ w) := Prod.ext rfl hz
    have hRoute : nativeRead .root P (raw.1,selectArray r raw.2)=(raw.1,(selectArray r raw.2 : X)) :=
      VisitStackNativeReadAddress.routed_eq .root P _ _
    exact hRoute.trans hPair
  have hCanon : DiscreteH D.frame μ .root (fun a z=>initialGram D.frame μ a z z) := .root
  have hBank := VisitStackOriginalInitialCurvatureBank.actual D height t choice g₁ g₂ x z y
  let T := fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z)
  have hH' : ENNReal.ofReal (H (nativeRead .root P (raw.1,selectArray r raw.2)) z)≤G := by
    rw [hRead',discreteH_unique D.frame μ hH hCanon]
    change ENNReal.ofReal (initialGram D.frame μ (w.1.1,comparisonZ g₁ g₂ w) z z)≤weighted t T
    rw [hBank,ENNReal.ofReal_sum_of_nonneg (fun a _=>VisitCoefficientRetainedRows.nonneg D ht choice _ _ _ _)]
    exact root_le D t T
  let Q := firstC D.q D.a 0*(∑a,(b₀ a)^2)
  have hQ : 0≤Q := by dsimp only [Q]; unfold firstC; have := D.pars.1; positivity
  calc
    _≤ENNReal.ofReal (Q*H (nativeRead .root P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_le_ofReal (hFirst raw b₀ z)
    _=ENNReal.ofReal Q*ENNReal.ofReal (H (nativeRead .root P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_mul hQ
    _≤_ := mul_le_mul_of_nonneg_left hH' zero_le

end
end ColdStartV13.VisitStackWholeTreePhysicalWRootTable
#print axioms ColdStartV13.VisitStackWholeTreePhysicalWRootTable.actual
