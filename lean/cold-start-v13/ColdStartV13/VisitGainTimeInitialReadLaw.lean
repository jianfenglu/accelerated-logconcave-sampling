import ColdStartV13.VisitGainTimeRootOnlySupport
import ColdStartV13.VisitImpulseCompactColumn
import ColdStartV13.VisitInitialSourceCoefficients

/-! Exact two-read law for the continuous initial path with no local
gain. Its first read is the original physical root. Its second is
the original finite-p normalized retained observation with the
genuine nonzero spare; no alternate joint realization is chosen. -/
namespace ColdStartV13.VisitGainTimeInitialReadLaw
open Set Finset MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSubarrayCoordinates
open ColdStartV13.VisitRetainedArrayBayes ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientReadJets ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitGainTimeRootOnlySupport ColdStartV13.VisitImpulseCompactColumn
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitSparePhysical ColdStartV13.VisitOuterArithmetic
open ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitRankOneGaussian
open private precisionGain_bounds from ColdStartV13.VisitSparePhysical
open scoped ENNReal
noncomputable section
variable {d : ℕ}
local notation "X" => Space d

def onlyRoot {n : ℕ} (i : Fin n) : ℝ := if i.val=0 then 1 else 0

def zeroLocal (p H : ℕ) : Reduction p H := fun _=>⟨0,by norm_num⟩

theorem table_off_root (p H : ℕ) (s : ℝ) (j : Fin (Total p H)) (hj : j≠0) :
    retained p H (zeroLocal p H) s j=0 := by
  refine Fin.cases (motive := fun j => j≠0 → retained p H (zeroLocal p H) s j=0) ?_ ?_ j hj
  · intro h
    exact (h rfl).elim
  · intro j _
    have hw (i : Fin (size p H)) : ClockScheduledRetainedColumn.reduced p H (zeroLocal p H) i=0 := by
      simp [ClockScheduledRetainedColumn.reduced,zeroLocal]
    let f : Fin (size p H+size p H)→ℝ := Fin.addCases
      (ClockScheduledRetainedColumn.reduced p H (zeroLocal p H)) (fun _ => (0:ℝ))
    have hf (k : Fin (size p H+size p H)) : f k=0 := by
      refine Fin.addCases (motive := fun i=>f i=0) ?_ ?_ k
      · intro i
        simp only [f,Fin.addCases_left,hw]
      · intro i
        simp only [f,Fin.addCases_right]
    change s*f j=0
    rw [hf,mul_zero]

theorem actual (μ : Measure X) [IsProbabilityMeasure μ]
    (grid H nw : ℕ) (hg : 1≤grid) (g₁ g₂ : ℝ) {w : ℝ} (hw : 10≤w) :
    let n := (paddedRows grid H nw g₁ g₂).length
    let β := precisionGain w
    let s := sampleLength (1/16) g₁ g₂
    let a := VisitReducedArrayGainGeometry.reduced (paddedCoeff grid H nw g₁ g₂) onlyRoot
    let b := observedColumn (spareCompletion a) (Fin.last n) β
    let e := full β (retained grid H (zeroLocal grid H) s)
    let old := (sourceRetainedJoint μ (lift (d:=d) b) β).fst
    let table := (sourceRetainedJoint μ (axis (d:=d) β e) β).fst
    old.map (fun y=>(readBlock 0 y,(lift (d:=d) b).adjoint y)) =
      table.map (fun y=>(readBlock 0 y,normalizedRead β e y)) := by
  intro n β s a b e old table
  have hn : 0<n := by simp [n,paddedRows]
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  obtain ⟨hb,hlo,_⟩ := precisionGain_bounds hw
  have hβ : β^2<1 := by
    change (Real.sqrt (w/(1+w)))^2<1
    rw [Real.sq_sqrt (div_nonneg (by linarith) (by linarith)),div_lt_one₀ (by linarith)]
    linarith
  have h₀ (j : Fin n) : 0≤onlyRoot j∧onlyRoot j≤1 := by
    unfold onlyRoot
    split_ifs <;> norm_num
  have hMa : mass a≤1/128 :=
    (VisitReducedArrayGainGeometry.reduced_mass (paddedCoeff grid H nw g₁ g₂) onlyRoot
      (fun j=>(h₀ j).1) (fun j=>(h₀ j).2)).trans (paddedCoeff_mass grid H nw hg g₁ g₂)
  have hSupp (j : Fin n) (hj : j≠0) : a j=0 := by
    have hj' : j.val≠0 := fun hh=>hj (Fin.ext hh)
    simp [a,VisitReducedArrayGainGeometry.reduced,onlyRoot,hj']
  have he₀ : a (0 : Fin n)=s := by
    have h : onlyRoot (0:Fin n)=1 := by simp [onlyRoot]
    change onlyRoot (0:Fin n)*paddedCoeff grid H nw g₁ g₂ 0=s
    rw [h,one_mul]
    exact paddedCoeff_initial grid H nw g₁ g₂
  have hAxis : axis (d:=d) β (full β a)=lift b := by
    unfold axis
    congr 1
    funext i
    rw [←congrFun (observed_full a (hMa.trans_lt (by norm_num)) hb) i,mul_div_cancel_left₀ _ hb.ne']
  have hMt : mass (retained grid H (zeroLocal grid H) s)≤β^2 := by
    obtain ⟨hs,hss⟩ := VisitGaussianDirection.sampleLength_small g₁ g₂
    have hn' : s^2*2≤1/128 := by
      change 0≤s at hs
      change s≤1/16 at hss
      nlinarith [mul_nonneg (sub_nonneg.mpr hss) (show 0≤1/16+s by positivity)]
    exact (retained_mass hg (zeroLocal grid H) s).trans (hn'.trans (by linarith))
  have hT : 0<Total grid H := by unfold Total; omega
  have ha₀ : VisitGainTimeRootOnlySupport.rootSlot n hn=0 :=
    Fin.ext (by simp [VisitGainTimeRootOnlySupport.rootSlot])
  have ht₀ : VisitGainTimeRootOnlySupport.rootSlot (Total grid H) hT=0 := Fin.ext rfl
  have h := pair_law (d:=d) μ hn hT hb hβ a (retained grid H (zeroLocal grid H) s)
    (fun j hj=>hSupp j (by simpa only [ha₀] using hj))
    (fun j hj=>table_off_root grid H s j (by simpa only [ht₀] using hj))
    (by rw [ha₀,ht₀,he₀];simp [retained,bare])
    (hMa.trans (by linarith)) hMt
  change ((sourceRetainedJoint μ (axis β (full β a)) β).fst).map
      (fun y=>(readBlock 0 y,normalizedRead β (full β a) y)) =
    table.map (fun y=>(readBlock 0 y,normalizedRead β e y)) at h
  rw [←axis_read β (full β a),hAxis] at h
  exact h

#print axioms table_off_root
#print axioms actual
end
end ColdStartV13.VisitGainTimeInitialReadLaw
