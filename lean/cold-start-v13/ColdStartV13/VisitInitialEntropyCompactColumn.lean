import ColdStartV13.VisitImpulseCompactObservedRaw

namespace ColdStartV13.VisitInitialEntropyCompactColumn
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.VisitImpulseCompactObservedRaw ColdStartV13.VisitImpulseTreeRestriction
open ColdStartV13.VisitImpulseCompactColumn ColdStartV13.VisitImpulseCompactPhysicalCoeff
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitActualTraceSlots
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientSourceBochner ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitOuterArithmetic
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
noncomputable section

variable {d n m p h : ℕ}
local notation "X" => Space d
local notation "Wn" => VisitTerminalAllLabels.size

/-- Physical zero coordinate, not an arbitrary descendant row. -/
theorem length_root (H : ℕ) (ζ : Reduction p H) (β s : ℝ) :
    full β (retained p H ζ s) ((0:Fin (Total p H)).castSucc)=s := by
  simp only [full,Fin.lastCases_castSucc]
  change s*1=s
  exact mul_one s

theorem cast_adjoint (eqn : n=m) (b : Fin n→ℝ) (y : ArraySpace n d) :
    (lift (d:=d) (fun j : Fin m=>b (j.cast eqn.symm))).adjoint (castArray eqn y)=
      (lift b).adjoint y := by
  subst m
  rfl

theorem cast_root {n m : ℕ} (eqn : n=m) (y : ArraySpace (n+1) d) :
    readBlock 0 (castArray (congrArg (·+1) eqn) y)=readBlock 0 y := by
  subst m
  rfl

/-- At true all-visits reduction one, the physical padded keep
leaves exactly the old finite-precision normalized read and the
distinguished spare. No distribution or read is recompleted. -/
theorem normalized_actual (hp : 1≤p) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let n := (paddedRows p (h+1) (Wn p h) g₁ g₂).length
    let eqn := paddedRows_length p (h+1) (Wn p h) g₁ g₂
    let β := precisionGain w
    let a := paddedCoeff p (h+1) (Wn p h) g₁ g₂
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let s := sampleLength (1/16) g₁ g₂
    let v := full β (retained p (h+1) (ones (p:=p) (h:=h)) s)
    ∀ y : ArraySpace (n+1) d,
      normalizedRead β (v ∘ select (p:=p) (h:=h)) (castArray (congrArg (·+1) eqn) y)=
        (lift b).adjoint y := by
  intro n eqn β a b s v y
  let η : Fin (physicalCount p h+Wn p h)→ℝ := fun j=>a (j.cast eqn.symm)
  let ζ := ones (p:=p) (h:=h)
  have hβ : 0<β := (precisionGain_bounds hw).1
  have hηe : physicalCoeffs ζ s=η := physical_literal (p:=p) (h:=h) g₁ g₂
  have hSmall : 0≤s ∧ s≤1/16 := VisitGaussianDirection.sampleLength_small g₁ g₂
  have hη : mass η<1 := by
    rw [←hηe,physical_mass]
    apply (retained_mass hp ζ s).trans_lt
    nlinarith [mul_nonneg hSmall.1 (sub_nonneg.mpr hSmall.2),hSmall.1,hSmall.2]
  have hCol : v ∘ select (p:=p) (h:=h)=full β η :=
    (same_column ζ s β).trans (congrArg (full β) hηe)
  have hAxis : axis (d:=d) β (v ∘ select (p:=p) (h:=h)) =
      lift (fun j=>b (j.cast (congrArg (·+1) eqn).symm)) := by
    unfold axis
    rw [hCol]
    congr 1
    have hcast := cast_observed eqn a β
    change (fun j=>full β η j/β)=(fun j=>observedColumn (spareCompletion a) (Fin.last n) β
      (j.cast (congrArg (·+1) eqn).symm))
    rw [hcast]
    funext j
    rw [←congrFun (observed_full η hη hβ) j]
    exact mul_div_cancel_left₀ _ hβ.ne'
  rw [←axis_read,hAxis,cast_adjoint]

#print axioms length_root
#print axioms cast_adjoint
#print axioms cast_root
#print axioms normalized_actual
end
end ColdStartV13.VisitInitialEntropyCompactColumn
