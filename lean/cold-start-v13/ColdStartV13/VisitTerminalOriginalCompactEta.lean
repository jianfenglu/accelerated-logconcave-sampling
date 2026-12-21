import ColdStartV13.VisitStackAuxiliaryCompactColumn

namespace ColdStartV13.VisitTerminalOriginalCompactEta
open Set Finset
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceSlots
open ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitReducedArrayGainGeometry
open ColdStartV13.VisitOuterArithmetic (sampleLength)
open ColdStartV13.ClockScheduledRetainedColumn (Reduction)
open ColdStartV13.VisitStackAuxiliaryCompactColumn (reduceAt reduceAt_mem)
noncomputable section
variable {grid h:ℕ}
local notation "Wn" => VisitStackAuxiliaryFullLabels.size

/-- The literal compact η used by both B_p and the one-row impulse has
the original small squared mass, and its root coordinate is the original
sampled length, not a re-normalized or independently selected parameter.
Both facts persist under the exact physical-size cast. -/
theorem actual (hg:1≤grid) (g₁ g₂:ℝ) (ζ:Reduction grid (h+1)) :
    let n := (paddedRows grid (h+1) (Wn grid h) g₁ g₂).length
    let m := physicalCount grid h+Wn grid h
    let e : n=m := paddedRows_length grid (h+1) (Wn grid h) g₁ g₂
    let ζ' := fun i=>reduceAt ζ (i.cast e)
    let c := paddedCoeff grid (h+1) (Wn grid h) g₁ g₂
    let η : Fin m→ℝ := fun i=>reduced c ζ' (i.cast e.symm)
    let i : Fin m := ⟨0,by
      change 0<physicalCount grid h+Wn grid h
      have h₀:0<physicalCount grid h := Nat.zero_lt_succ _
      omega⟩
    (∑j,(η j)^2)≤1/128 ∧ η i=sampleLength (1/16) g₁ g₂ := by
  intro n m e ζ' c η i
  have h₀(j:Fin n):0≤ζ' j:=(reduceAt_mem ζ (j.cast e)).1
  have h₁(j:Fin n):ζ' j≤1:=(reduceAt_mem ζ (j.cast e)).2
  have hmass : (∑j,(reduced c ζ' j)^2)≤1/128 :=
    (reduced_mass c ζ' h₀ h₁).trans (paddedCoeff_mass grid (h+1) (Wn grid h) hg g₁ g₂)
  have hs : (∑j,(η j)^2)=∑j,(reduced c ζ' j)^2 :=
    Fintype.sum_equiv (finCongr e.symm) _ _ (fun _=>rfl)
  refine ⟨hs.trans_le hmass,?_⟩
  let i₀:Fin n:=⟨0,by simp [n,paddedRows]⟩
  have hci:i.cast e.symm=i₀:=Fin.ext rfl
  have hic:i₀.cast e=i:=Fin.ext rfl
  have hp0:0<physicalCount grid h:=Nat.zero_lt_succ _
  have hroot : ζ' i₀=1 := by
    change reduceAt ζ (i₀.cast e)=1
    rw [hic]
    simp [reduceAt,i,hp0]
  calc
    η i = reduced c ζ' i₀ := congrArg (reduced c ζ') hci
    _ = c i₀ := by simp only [reduced,hroot,one_mul]
    _ = _ := paddedCoeff_initial grid (h+1) (Wn grid h) g₁ g₂
end
end ColdStartV13.VisitTerminalOriginalCompactEta
#print axioms ColdStartV13.VisitTerminalOriginalCompactEta.actual

