import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitStackAuxiliaryFullLabels
import ColdStartV13.VisitStackOriginalFullW
import ColdStartV13.VisitStackWholeTreePhysicalInverse
import ColdStartV13.VisitStackWholeTreeMixedPrice
import ColdStartV13.VisitStackWholeTreeSmallBudget
import ColdStartV13.VisitStackInverseDefect
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitTerminalRoughLagCard

/-! The same fitted ancestral chart satisfies both small first-derivative
estimates, even at nonzero terminal gain. Rows outside the chronology are
the identity; no estimate pays a reciprocal minimum radius. -/
namespace ColdStartV13.V0806ChronologicalFirst
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ComparisonPhysicalDraws (readBlock)
open ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitNativeChronologicalBridge
open ColdStartV13.VisitStackProgramRoutes ColdStartV13.VisitStackArrayRows
open ColdStartV13.VisitStackScaleConjugacy ColdStartV13.VisitStackScaledPath
open ColdStartV13.VisitStackNativeFibreChart ColdStartV13.VisitStackMixedScale
open ColdStartV13.VisitStackScheduleNativeProbe (rowPrice)
open ColdStartV13.VisitStackArrayScale (unitRadii)
open ColdStartV13.VisitStackProgramRegularity
open ColdStartV13.VisitStackFullSourceLaw (fitted)
open ColdStartV13.VisitStackOriginalFullW (fitted_eq)
open ColdStartV13.VisitStackWholeTreePhysicalInverse (Row)
open ColdStartV13.VisitPhysicalDiagonalMark (scale)
open ColdStartV13.VisitTraceExtension (parallelChart_jets)
open ColdStartV13.VisitTriangularTrace (Tape)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open scoped NNReal ContDiff
noncomputable section
variable {d m n h : ℕ}
local notation "X" => Space d
local notation "S" => State d m

theorem radius_cap (R : Radii n) (hR : unitRadii R) (i : Idx n) : relativeRadius R i≤1 := by
  induction R with
  | root => exact le_rfl
  | append R τ hτ ih =>
    cases i with
    | inl i => exact ih hR.1 i
    | inr i => exact hR.2

/-- Includes the inverse derivative defect, not only the Lipschitz bound
of its radius-conjugate. Here the scales are the actual ancestral radii. -/
def First (D : Data d) (r : Slots m n) (R : Radii n) (C : S≃S) : Prop :=
  let s := assignedRadius r R
  let hs := fun k=>(assignedRadius_pos r R k).ne'
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) s hs)
  let G := (L.symm.toEquiv.trans C).trans L.toEquiv
  let B := 528482304*D.q⁻¹^12*D.a
  (∀ j,|s j|≤1) ∧ (∀ y,(C y).1=y.1) ∧
    (∀ y,‖fderiv ℝ (fun z : S=>(C (L.symm z)).2-(L.symm z).2) y‖≤B) ∧
    LipschitzWith 2 G.symm ∧
    (∀ y,‖fderiv ℝ (fun z : S=>(L.symm (G.symm z)).2-(L.symm z).2) y‖≤2*B)

set_option maxHeartbeats 650000 in
theorem actual (D : Data d) (height : D.H=h+1) (hn : n≤D.k)
    (R : Radii n) (P : Program X n) (hFib : KnownFibres P) (hR : unitRadii R)
    (hw : weightsOk (scaled R P)) (hS : smallBlocks (rowPrice D.A D.k D.k16) (scaled R P))
    (hM : mixedBlocks (rowPrice D.A D.k D.k16) R P)
    (r : Slots (M D.p h) n) (hr : r.rows.Nodup)
    (e : Tape X n≃Tape X n) (he : ∀z,e z=VisitStackScaledPath.chart P z)
    (heD : ContDiff ℝ 3 e) (heI : ContDiff ℝ 3 e.symm) :
    First D r R (fitted r hr e) := by
  classical
  let m := M D.p h
  let C := fitted r hr e
  let s := assignedRadius r R
  let hs := fun k=>(assignedRadius_pos r R k).ne'
  let B : NNReal := ⟨264241152*D.q⁻¹^11*D.a,by
    have := D.frame.q_pos; have := D.pars.1; positivity⟩
  obtain ⟨c,hp,ho,_,_⟩ := native_equiv P hFib
  have heq : C=fullFor r hr c := fitted_eq r hr P e c he hp ho
  have hPos (y : State d m) : (C y).1=y.1 := by
    have hf := select_full r hr c y
    rw [←heq,select_pair,select_pair] at hf
    exact (congrArg Prod.fst hf).trans (hp _)
  have hA : 90≤D.A := by have := D.hA; omega
  have hm : (m:ℝ)≤D.q⁻¹ := by
    dsimp only [m]
    rw [show h=D.H-1 by omega]
    exact (VisitTerminalRoughLagCard.actual D).1
  have hsmall := VisitStackWholeTreeSmallBudget.actual (m:=m) hA D.k16 rfl D.cut hm
  have hc : ((((m:NNReal)+1)*B):ℝ) =
      ((m:ℝ)+1)*(264241152*D.q⁻¹^11*D.a) :=
    congrArg₂ (fun x z : ℝ=>(x+1)*z) (NNReal.coe_natCast m) rfl
  have hHalf : ((((m:NNReal)+1)*B):ℝ)≤1/2 := by
    rw [hc]
    exact hsmall.2.trans (by norm_num)
  have hMix : LipschitzWith B (mixedDisp R P) :=
    VisitStackWholeTreeMixedPrice.actual hA D.k16 rfl D.cut hn R P hw hS hM
  have hRad (k : Fin m) : |s k|≤1 := by
    rw [abs_of_pos (assignedRadius_pos r R k)]
    by_cases hk : k∈r.rows
    · obtain ⟨i,rfl⟩ := rows_label r k hk
      exact (assignedRadius_at r hr R i).trans_le (radius_cap R hR i)
    · exact (assignedRadius_off r R k hk).le
  have hRows (k : Fin m) (hk : k∈r.rows) : Nonempty (Row C s k B) := by
    obtain ⟨i,hi⟩ := rows_label r k hk
    exact ⟨⟨n,r,hr,R,P,c,i,hi,hp,ho,(fun y=>by rw [heq]),assignedRadius_at r hr R,hMix⟩⟩
  have hOff (k : Fin m) (hk : k∉r.rows) (y : State d m) :
      readBlock k (C y).2=readBlock k y.2 := by
    obtain ⟨x,a⟩ := y
    rw [heq,full_array r hr c hp,map_add,fill_off r _ k hk,add_zero]
  obtain ⟨hD,hL⟩ := VisitStackWholeTreePhysicalInverse.actual C hPos s hs hRad
    (fun k=>k∈r.rows) hHalf hRows hOff
  have hC : ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm :=
    parallelChart_jets (r.pack (d:=d)) r.fill (pack_fill r hr) e heD heI
  let L := (ContinuousLinearEquiv.refl ℝ X).prodCongr (scale (d:=d) s hs)
  have hPrice (y : State d m) : ‖fderiv ℝ (fun z : State d m=>(C (L.symm z)).2-(L.symm z).2) y‖≤
      528482304*D.q⁻¹^12*D.a := (hD y).trans (hc.trans_le hsmall.1)
  exact ⟨hRad,hPos,hPrice,hL,VisitStackInverseDefect.conjugatedInverse C L
    (hC.1.differentiable (by norm_num)) (hC.2.differentiable (by norm_num)) hPrice hL⟩

#print axioms actual
end
end ColdStartV13.V0806ChronologicalFirst

#assert_standard_axioms ColdStartV13.V0806ChronologicalFirst.actual
