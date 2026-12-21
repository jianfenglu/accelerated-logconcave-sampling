import ColdStartV13.VisitStackWholeTreeFrozenHSTested
import ColdStartV13.VisitStackWholeTreePhysicalRadius
import ColdStartV13.VisitStackOriginalInitialCurvatureBank
import ColdStartV13.VisitStackNativeReadAddress
import ColdStartV13.VisitStackWholeTreeRootPhysicalRow
import ColdStartV13.VisitCoefficientTableSelection
import ColdStartV13.VisitStackScheduledRoutedBudget
import ColdStartV13.VisitStackWholeTreeSlotCharts

namespace ColdStartV13.VisitStackWholeTreePhysicalHSRootTable
open Set MeasureTheory ContinuousLinearMap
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
open ColdStartV13.VisitNativeChronologicalBridge (dArray selectPair selectArray select_pair label relativeRadius)
open ColdStartV13.VisitStackScaledPath (Program chart uniform_prefix smallBlocks)
open ColdStartV13.VisitStackScaleConjugacy (scaled)
open ColdStartV13.VisitStackDisplacement (displacement)
open ColdStartV13.VisitStackArrayRows (Idx)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitStackWholeTreePhysicalRadius (physicalRadius bounds at_slot)
open ColdStartV13.VisitGramGeometry (hsSq)
open ColdStartV13.VisitStackProgramRoutes (Reads)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono nativeRead)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackPureGlobalFirst (DiscreteH)
open ColdStartV13.VisitStackPureInitialRowPrice (initialGram)
open ColdStartV13.VisitStackDiscreteCurvatureUnique (discreteH_unique)
open ColdStartV13.VisitStackWholeNativeDerivative (secondC)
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

set_option maxHeartbeats 600000 in
/-- The original initial row of the exact radius-paid frozen W
Frobenius test, using actual B_c and the same retained root table.
Neither the raw inverse query nor the frozen observed array
is replaced by that of the single-slot fitted chart. -/
theorem actual (D : Data d) (height : D.H=h+1) {t : ℝ} (ht : t∈Icc 0 (1/2))
    (choice : D.ClockChoice) (g₁ g₂ : ℝ)
    (ν : Measure X) [IsProbabilityMeasure ν]
    (E₀ : B D.p h d≃B D.p h d) (C : State d (M D.p h)≃State d (M D.p h))
    (hC : C=native (E₀.trans (shearPack (1/2))))
    (hE : Differentiable ℝ (native E₀)) (hI : Differentiable ℝ (native E₀).symm)
    (hPos : ∀y,(native E₀ y).1=y.1)
    (hY : ∀y,(C y).1=rootReadout D.frame g₁ g₂ 1 (draw g₁ g₂ (pack D.p h d y)))
    (hZ : ∀y,(C y).1=y.1+(1/2:ℝ) • peek (slot (p:=D.p) (h:=h) none) (C y))
    (x z : X) (y : ArraySpace (Total D.p D.H+1) d) (b₀ : Fin (M D.p h)→ℝ)
    {I : Type} [Fintype I] (basis : OrthonormalBasis I ℝ X) :
    let sr := physicalRadius D.q (p:=D.p) (h:=h)
    let hs := fun k=>(bounds D.frame k).1.ne'
    let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) sr hs)
    LipschitzWith 2 ((L.symm.toEquiv.trans (native E₀)).trans L.toEquiv).symm →
    let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
    let raw := (x,keep (select (p:=D.p) (h:=h)) y')
    let k := slot (p:=D.p) (h:=h) none
    let G := weighted t (fun a=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x a y z))
    let E := native E₀
    let W := fun u : X=>readBlock k (dArray E (E.symm (u,(E raw).2)) (lift b₀ z)-lift b₀ z)
    let qHS := secondC D.q D.a 0 (Fintype.card (Cube D.p))*(8*(2+2*((0:ℕ):ℝ)))^2
    ENNReal.ofReal (hsSq basis (fderiv ℝ (fun u=>sr k • W u) x))≤
      ENNReal.ofReal (qHS*(∑a,(b₀ a)^2))*G := by
  intro sr hs L hInv y' raw k G E W qHS
  have hA : 90≤D.A := by have h := D.hA; omega
  obtain ⟨b,e,_,hReal,hFib,hSmooth,hWeight,hSmall,hMixed,_,heD,heI,he,hRead⟩ :=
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
  let Q := rowPrice D.A D.k D.k16
  have hb : (Q:ℝ)*(2*(2+2*(D.k:ℝ)))≤1/4 :=
    (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut (by omega : 0≤D.k)).2.1
  have hb' : Q*(2*(2+2*(D.k:NNReal)))≤1/4 := by exact_mod_cast hb
  have hb₁ : Q≤(1/4:NNReal) := by
    have h₁ : (1:ℝ)≤2*(2+2*(D.k:ℝ)) := by linarith [show (0:ℝ)≤D.k by positivity]
    exact NNReal.coe_le_coe.mp ((le_mul_of_one_le_right Q.coe_nonneg h₁).trans hb)
  have hL := uniform_prefix (scaled .root P) (Nat.zero_le D.k) hWeight hSmall
    (NNReal.coe_le_coe.mp (by norm_num : ((1/4:NNReal):ℝ)≤1)) hb₁ hb'
  have hChart : LipschitzWith 2 (chart (scaled .root P)) := by
    have e' : (fun y=>y+displacement (chart (scaled .root P)) y)=chart (scaled .root P) := by
      funext y
      unfold displacement
      abel
    have hc := LipschitzWith.id.add hL
    change LipschitzWith (1+1/4:NNReal) (fun y=>y+displacement (chart (scaled .root P)) y) at hc
    rw [e'] at hc
    exact hc.weaken (NNReal.coe_le_coe.mp (by norm_num : ((1+1/4:NNReal):ℝ)≤2))
  have hScale (i : Idx 0) : sr (label r i)=relativeRadius .root i :=
    at_slot D.q (none : VisitStackAuxiliaryFullLabels.Ix D.p h)
  obtain ⟨H,hH,_,hFrozen⟩ := VisitStackWholeTreeFrozenHSTested.actual (B:=D.A) (K:=D.k) (s:=D.s)
    hA D.k16 rfl D.cut D.hk D.hsc D.hU D.hlip D.x₀ D.hmode .root P
    (smooth_mono (by norm_num) P hSmooth) hReal hFib trivial hWeight hMixed hcap hChart
    r hr e he heD heI E hPos hE hI (():Idx 0) hRow sr hs hScale hInv
  have hX : E.symm (x,(E raw).2)=raw := by
    have hPair : (x,(E raw).2)=E raw := Prod.ext (hPos raw).symm rfl
    rw [hPair,E.symm_apply_apply]
  have hTest := hFrozen basis (E raw).2 b₀ x z
  have hSlot : label r (():Idx 0)=k := rfl
  dsimp only at hTest
  rw [hSlot] at hTest
  change hsSq basis (fderiv ℝ (fun u=>sr k • W u) x)≤
    qHS*(∑i,(b₀ i)^2)*H (nativeRead .root P (x,selectArray r (E.symm (x,(E raw).2)).2)) z at hTest
  rw [hX] at hTest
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
  let Cq := qHS*(∑a,(b₀ a)^2)
  have hSecond : 0≤secondC D.q D.a 0 (Fintype.card (Cube D.p)) := by
    have ha : (0:ℝ)≤D.a := D.pars.1.le
    unfold secondC
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_add,add_zero,mul_one]
    exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg
      (mul_nonneg (by norm_num) (sq_nonneg _)) ha) (sq_nonneg _))
  have hQ : 0≤Cq := mul_nonneg (mul_nonneg hSecond (sq_nonneg _))
    (Finset.sum_nonneg (fun i _=>sq_nonneg (b₀ i)))
  calc
    _≤ENNReal.ofReal (Cq*H (nativeRead .root P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_le_ofReal hTest
    _=ENNReal.ofReal Cq*ENNReal.ofReal (H (nativeRead .root P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_mul hQ
    _≤_ := mul_le_mul_of_nonneg_left hH' zero_le

end
end ColdStartV13.VisitStackWholeTreePhysicalHSRootTable
#print axioms ColdStartV13.VisitStackWholeTreePhysicalHSRootTable.actual
