import ColdStartV13.VisitStackWholeTreeSameRow

namespace ColdStartV13.VisitStackWholeTreeSlotCharts
open MeasureTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTraceExtension
open ColdStartV13.VisitStackAuxiliaryFullLabels
open ColdStartV13.VisitTerminalFullArrayPack (pack fill native outside)
open ColdStartV13.VisitTerminalAllNodeTape (B source)
open ColdStartV13.VisitTerminalRealizeInput (draw realized)
open ColdStartV13.VisitStackAuxiliaryBPNativeShear (shearPack factor shearAmbient)
open ColdStartV13.VisitContinuousReadoutGrowth (rootReadout)
noncomputable section
variable {d p h : ℕ} {q L : ℝ}
local notation "X" => Space d
local notation "S" => State d (M p h)
local notation "A" => B p h d

/-- Attach the actual continuous initial B_c chart to the root slot
of the very same selected full-tree preshear. -/
theorem root (F : Frame p q L X) (g₁ g₂ : ℝ) (E₀ : A≃A) (C : S≃S)
    (hC : C=native (E₀.trans (shearPack (1/2))))
    (hY : ∀ y : S,(C y).1=rootReadout F g₁ g₂ 1 (draw g₁ g₂ (pack p h d y)))
    (hZ : ∀ y : S,(C y).1=y.1+(1/2:ℝ) • peek (slot none) (C y))
    (e : Tape X 0≃Tape X 0)
    (hInitial : ∀ z : Input p (h+1) d,rootReadout F g₁ g₂ 1 z=
      z.1.1+(1/2:ℝ) • (e (z.1.1,comparisonZ g₁ g₂ z)).2) :
    let r : Slots (M p h) 0 := .root (slot none)
    let hr : r.rows.Nodup := List.nodup_singleton _
    ∀ y : S,readBlock (slot none) (native E₀ y).2=
      readBlock (slot none) (VisitNativeTraceReinsertion.chart r hr e y).2 := by
  intro r hr y
  let b : A := pack p h d y
  let z := draw g₁ g₂ b
  have hRaw₀ : source g₁ g₂ z=b := realized g₁ g₂ b
  have hRaw : (z.1.1,comparisonZ g₁ g₂ z)=r.pack y :=
    congrArg (fun a : A=>a.1) hRaw₀
  have hX : z.1.1=y.1 := rfl
  have hInput : y.1+(1/2:ℝ) • peek (slot none) (C y)=
      y.1+(1/2:ℝ) • (e (r.pack y)).2 := by
    calc
      _=(C y).1 := (hZ y).symm
      _=rootReadout F g₁ g₂ 1 z := hY y
      _=_ := by rw [hInitial z,hRaw,hX]
  have hs := congrArg ((2:ℝ) • ·) (add_left_cancel hInput)
  have hc : peek (slot none) (C y)=(e (r.pack y)).2 := by
    simpa only [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] using hs
  have hShear : (C y).2=(native E₀ y).2 := by
    rw [hC]
    have hp := congrArg (fun a : S=>a.2) (congrFun (factor E₀ (1/2)) y)
    simpa only [Function.comp_apply,shearAmbient] using hp
  have hEq := read_replace (r.pack (d:=d)) r.fill (pack_fill r hr) e y
  have hRead := congrArg (fun a : Tape X 0=>a.2) hEq
  change peek (slot none) (VisitNativeTraceReinsertion.chart r hr e y)=(e (r.pack y)).2 at hRead
  change readBlock (slot none) (native E₀ y).2=
    readBlock (slot none) (VisitNativeTraceReinsertion.chart r hr e y).2
  rw [←hShear]
  exact hc.trans hRead.symm

/-- A nonphysical block contains no fictitious correction; it stays
unchanged pointwise in the genuine full preshear. -/
theorem off (E₀ : A≃A) (k : Fin (M p h)) (hk : ∀j : Ix p h,slot j≠k) (y : S) :
    readBlock k (native E₀ y).2=readBlock k y.2 := by
  change peek k (y+fill p h d (E₀ (pack p h d y)-pack p h d y))=peek k y
  rw [map_add,outside k hk,add_zero]

/-- Fill the whole ambient output family, using actual tagged
chronological charts and identity only on untouched blocks. -/
theorem family (E₀ : A≃A) (E : Ix p h→S≃S) (hE : ∀j,Differentiable ℝ (E j))
    (hMatch : ∀j y,readBlock (slot j) (native E₀ y).2=readBlock (slot j) (E j y).2) :
    ∃ D : Fin (M p h)→S≃S,
      (∀ k,Differentiable ℝ (D k)) ∧
      (∀ k y,readBlock k (native E₀ y).2=readBlock k (D k y).2) := by
  classical
  let D := fun k : Fin (M p h)=>if hk : ∃ j : Ix p h,slot j=k then E hk.choose else Equiv.refl S
  refine ⟨D,?_,?_⟩
  · intro k
    dsimp only [D]
    split_ifs with hk
    · exact hE hk.choose
    · exact differentiable_id
  · intro k y
    dsimp only [D]
    split_ifs with hk
    · let j := hk.choose
      have he : slot j=k := hk.choose_spec
      exact (congrArg (fun ix=>readBlock ix (native E₀ y).2) he.symm).trans
        ((hMatch j y).trans (congrArg (fun ix=>readBlock ix (E j y).2) he))
    · exact off E₀ k (fun j hj=>hk ⟨j,hj⟩) y

end
end ColdStartV13.VisitStackWholeTreeSlotCharts
#print axioms ColdStartV13.VisitStackWholeTreeSlotCharts.root
#print axioms ColdStartV13.VisitStackWholeTreeSlotCharts.off
#print axioms ColdStartV13.VisitStackWholeTreeSlotCharts.family
