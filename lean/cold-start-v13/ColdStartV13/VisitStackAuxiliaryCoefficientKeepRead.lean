import ColdStartV13.VisitStackAuxiliaryCompactColumnPoint

namespace ColdStartV13.VisitStackAuxiliaryCoefficientKeepRead
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitActualMixedGainTape
open ColdStartV13.VisitReducedArrayGainGeometry ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitOuterArithmetic
open ColdStartV13.VisitStackAuxiliaryFullLabels ColdStartV13.VisitStackAuxiliaryTreeRestriction
open ColdStartV13.VisitStackAuxiliaryCompactColumn ColdStartV13.VisitStackAuxiliaryRetainKeep
open ColdStartV13.ClockScheduledRetainedColumn (Total Reduction)
open ColdStartV13.VisitCoefficientPhysicalPath (full retained)
open ColdStartV13.VisitCoefficientReadJets (normalizedRead z)
open scoped RealInnerProductSpace
noncomputable section
variable {grid h d : ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (Total grid (h+1)+1) d
local notation "M" => VisitStackAuxiliaryFullLabels.size grid h

/-- Full and compact conditional coefficient scores use literally the
same normalized rank-one observation and the same conditional source.
It is an equality before averaging, including arbitrary retain weights. -/
theorem actual (hg : 1≤grid) (ζ : Reduction grid (h+1)) (g₁ g₂ : ℝ)
    {p : ℝ} (hp : 10≤p) :
    let len := sampleLength (1/16) g₁ g₂
    let β := precisionGain p
    let eqn := paddedRows_length grid (h+1) M g₁ g₂
    let R := fun i=>reduceAt ζ (i.cast eqn)
    let η : Fin (physicalCount grid h+M)→ℝ :=
      fun i=>reduced (paddedCoeff grid (h+1) M g₁ g₂) R (i.cast eqn.symm)
    let b := observedColumn (spareCompletion η) (Fin.last _) β
    let e := full β (retained grid (h+1) ζ len)
    let K := keep (d:=d) (select (p:=grid) (h:=h))
    ∀ y : A,normalizedRead β e y=(lift (d:=d) b).adjoint (K y) := by
  intro len β eqn R η b e K y
  have hE : e ∘ select (p:=grid) (h:=h)=fun j=>β*b j :=
    VisitStackAuxiliaryCompactColumnPoint.actual hg ζ g₁ g₂ hp
  have hS : ∀i,i∉Finset.univ.map (select (p:=grid) (h:=h))→e i=0 := coeff_support ζ len β
  have hb : 0<β := Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  change β⁻¹ • (lift e).adjoint y=(lift b).adjoint (K y)
  rw [read_keep (select (p:=grid) (h:=h)) e hS,ContinuousLinearMap.comp_apply,hE]
  apply PiLp.ext
  intro i
  simp only [PiLp.smul_apply,smul_eq_mul,adjoint_apply_coord]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (β⁻¹*β)*(b j*(K y) (j,i)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hb.ne',one_mul]

end
end ColdStartV13.VisitStackAuxiliaryCoefficientKeepRead
#print axioms ColdStartV13.VisitStackAuxiliaryCoefficientKeepRead.actual
