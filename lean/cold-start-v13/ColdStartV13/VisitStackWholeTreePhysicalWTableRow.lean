import ColdStartV13.VisitStackWholeTreeFirstTestedRow
import ColdStartV13.VisitStackWholeTreeTaggedCurvatureBundle
import ColdStartV13.VisitStackOriginalNativeCurvatureBudget
import ColdStartV13.VisitStackScheduledRoutedBudget

namespace ColdStartV13.VisitStackWholeTreePhysicalWTableRow
open Set MeasureTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitGrid ColdStartV13.VisitController ColdStartV13.VisitTriangularTrace
open ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.VisitStackAuxiliaryFullChronology (fullSlots rows_nodup)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (select)
open ColdStartV13.VisitSubarrayCoordinates (keep)
open ColdStartV13.VisitTerminalRealizeInput (draw)
open ColdStartV13.VisitTerminalFullArrayPack (pack)
open ColdStartV13.VisitNativeChronologicalBridge (dArray selectArray)
open ColdStartV13.VisitStackScaledPath (Program weightsOk)
open ColdStartV13.VisitStackScaleConjugacy
open ColdStartV13.VisitStackProgramRegularity ColdStartV13.VisitStackArrayScale
open ColdStartV13.VisitStackNativeLeaves ColdStartV13.VisitStackNativeFibreChart
open ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackOriginalTaggedEndpoint (TaggedEndpoint)
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitScheduledInverseScore (priceC)
open ColdStartV13.VisitStackWholeTreeFirstTestedRow (firstC)
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.VisitStackPhysicalJetField (smooth_mono nativeRead)
open ColdStartV13.VisitFreshLocalRows (Times)
open ColdStartV13.VisitCoefficientWeightedTable (weighted)
open ColdStartV13.GibbsCurvature
open ColdStartV13.ScheduledComparisonLaw
open scoped ENNReal NNReal ContDiff BigOperators
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d

/-- Single original physical W row paid by the genuine retained table
on the same raw input and normalized vector, before summing over output
slots or performing any Ω/Tonelli step. -/
theorem actual (D : Data d) (height : D.H=h+1)
    (i j : Clock D.p) (hi : i∈rootIndices D.p)
    (l : List (Clock D.p)) (hl : l.length+1≤h)
    (R : Radii (l.length+1)) (P : Program X (l.length+1))
    (hTag : TaggedEndpoint (depth:=h) D.frame i l R P)
    (hReal : Realized D.frame D.p1 R P)
    (hFib : KnownFibres P) (hS : smooth 3 P) (hR : unitRadii R)
    (hW : weightsOk (scaled R P)) (hmix : mixedBlocks (rowPrice D.A D.k D.k16) R P)
    (e : Tape X (l.length+1)≃Tape X (l.length+1))
    (he : ∀z,e z=VisitStackScaledPath.chart P z)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm)
    (C : State d (M D.p h)≃State d (M D.p h))
    (hC : Differentiable ℝ C) (k : Fin (M D.p h)) :
    let r := fullSlots i hi (j::l) hl
    let hr := rows_nodup i hi (j::l) hl
    (∀y,readBlock k (C y).2=readBlock k (fitted r hr e y).2) →
    ∀ {t : ℝ},t∈Icc 0 (1/2)→∀ (choice : D.ClockChoice) (_u : Times)
      (_g₁ _g₂ : ℝ) (x z : X) (y : ArraySpace (Total D.p D.H+1) d)
      (b : Fin (M D.p h)→ℝ),
      let y' : ArraySpace (Total D.p (h+1)+1) d := (congrArg (fun k=>Total D.p k+1) height) ▸ y
      let raw := (x,keep (select (p:=D.p) (h:=h)) y')
      let S := weighted t (fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z))
      ENNReal.ofReal (‖readBlock k (dArray C raw (lift b z)-lift b z)‖^2)≤
        ENNReal.ofReal (firstC D.q D.a (l.length+1)*(∑k,(b k)^2))*
          (((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
  intro r hr hRow t ht choice u g₁ g₂ x z y b y' raw S
  have hA : 90≤D.A := by have := D.hA; omega
  have hH : h≤D.k := by
    have hh : D.H≤D.k := Nat.div_le_self _ _
    omega
  have hN : l.length+1≤D.k := hl.trans hH
  have hcap : ((rowPrice D.A D.k D.k16:NNReal):ℝ)*(2+2*((l.length+1:ℕ):ℝ))≤1/4 :=
    (VisitStackScheduledRoutedBudget.actual_budget hA D.k16 rfl D.cut hN).1
  obtain ⟨T,hT,_,hFirst⟩ := VisitStackWholeTreeFirstTestedRow.actual hA D.k16 rfl D.cut
    D.hk D.hsc D.hU D.hlip D.x₀ D.hmode R P (smooth_mono (by norm_num) P hS)
    hReal hFib hR hW hmix hcap r hr e he heD heI C hC k hRow
  let ν := gibbs (scaledPotential D.U D.a)
  let jRaw := draw g₁ g₂ (pack D.p h d raw)
  have hAddress : T (nativeRead R P (raw.1,selectArray r raw.2)) z=
      VisitStackNativeCurvatureAddress.rawEnergy D.frame ν i u g₁ g₂ jRaw z (j::l) :=
    VisitStackWholeTreeTaggedCurvatureRead.actual i j hi l hl R P hTag hR ν u g₁ g₂ raw z T hT
  have hBound := VisitStackOriginalNativeCurvatureBudget.actual D height i hi ht choice u g₁ g₂ x z y
    (j::l) hl
  let V := fun k=>ENNReal.ofReal (VisitCoefficientRetainedRows.row D t choice x k y z)
  have hV : weighted 0 V≤S := by
    change weighted 0 V≤weighted t V
    unfold weighted
    simp only [zero_pow (by decide : (2:ℕ)≠0),ENNReal.ofReal_zero,zero_mul,add_zero]
    exact self_le_add_right _ _
  have hCost : ENNReal.ofReal (T (nativeRead R P (raw.1,selectArray r raw.2)) z)≤
      (((l.length+1+1:ℕ):ℝ≥0∞)*S) := by
    rw [hAddress]
    have hB : ENNReal.ofReal (VisitStackNativeCurvatureAddress.rawEnergy D.frame ν i u g₁ g₂ jRaw z (j::l))≤
        (((l.length+1+1:ℕ):ℝ≥0∞)*weighted 0 V) := hBound
    exact hB.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  let Q := firstC D.q D.a (l.length+1)*(∑k,(b k)^2)
  have hQ : 0≤Q := by dsimp only [Q]; unfold firstC; have := D.pars.1; positivity
  calc
    _≤ENNReal.ofReal (Q*T (nativeRead R P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_le_ofReal (hFirst raw b z)
    _=ENNReal.ofReal Q*ENNReal.ofReal (T (nativeRead R P (raw.1,selectArray r raw.2)) z) :=
      ENNReal.ofReal_mul hQ
    _≤_ := mul_le_mul_of_nonneg_left hCost (by positivity)

end
end ColdStartV13.VisitStackWholeTreePhysicalWTableRow
#print axioms ColdStartV13.VisitStackWholeTreePhysicalWTableRow.actual
