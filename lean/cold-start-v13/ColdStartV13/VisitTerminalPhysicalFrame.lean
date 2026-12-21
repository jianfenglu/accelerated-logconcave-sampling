import ColdStartV13.VisitTerminalNoisyRow
namespace ColdStartV13.VisitTerminalPhysicalFrame
open VisitArrayConditioning VisitSparePhysical VisitOuterArithmetic Real WithLp
noncomputable section
abbrev Coeff (k H : ℕ) := EuclideanSpace ℝ (Option (Fin (actualCount k H)))
local notation "ip" => inner ℝ
def zeroId (k H : ℕ) : Fin (actualCount k H) := ⟨0,by simp [actualCount]⟩
def col (k H : ℕ) (g j : ℝ) : Coeff k H := toLp 2 (fun t => t.elim 0 (actualDirection k H g j))
def axis {k H : ℕ} (t : Option (Fin (actualCount k H))) : Coeff k H := EuclideanSpace.single t 1
def f0 (k H : ℕ) : Coeff k H := axis none
def fS (k H : ℕ) : Coeff k H := axis (some (spareID k H))
def fStar (k H : ℕ) : Coeff k H := axis (some (zeroId k H))
def ell (k H : ℕ) (g j : ℝ) : Coeff k H := (spareSize k H g j)⁻¹ • fS k H - f0 k H
def impulse (k H : ℕ) (g j : ℝ) : Coeff k H := sampleLength (1/16) g j • (col k H g j+f0 k H)-fStar k H
def chi (k H : ℕ) (g j : ℝ) := ((spareSize k H g j)^2)⁻¹
theorem axis_left {k H : ℕ} (t : Option (Fin (actualCount k H))) (v : Coeff k H) :
    ip (axis t) v=v t := by simp [axis,EuclideanSpace.inner_single_left]
theorem axis_right {k H : ℕ} (t : Option (Fin (actualCount k H))) (v : Coeff k H) :
    ip v (axis t)=v t := by simp [axis,EuclideanSpace.inner_single_right]
theorem axis_pair {k H : ℕ} (a b : Option (Fin (actualCount k H))) :
    ip (axis a) (axis b)=if a=b then 1 else 0 := by
  rw [axis_left]; exact PiLp.single_apply 2 ℝ b 1 a
theorem first_coord (k H : ℕ) (g j : ℝ) :
    actualDirection k H g j (zeroId k H)=sampleLength (1/16) g j := by
  rfl
theorem unit {k H : ℕ} (hk : 1≤k) (g j : ℝ) : ip (col k H g j) (col k H g j)=1 := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  change inner ℝ (0:ℝ) 0+∑ i,inner ℝ (actualDirection k H g j i) (actualDirection k H g j i)=1
  simpa [Real.inner_apply,←pow_two] using actualDirection_unit_sum hk H g j
theorem coords {k H : ℕ} (hk : 1≤k) (g j : ℝ) :
    let e := col k H g j
    let l := ell k H g j
    let n := impulse k H g j
    let χ := chi k H g j
    ip e e=1 ∧ ip l l=1+χ ∧ ip l e=1 ∧ ip l n=0 ∧ ip e n=0 ∧ ip n n=1 ∧
      0≤χ ∧ χ≤128/127 := by
  dsimp only
  have hρ := spareSize_budget hk H g j
  have hS : spareID k H≠zeroId k H := by
    intro h
    have hV := congrArg Fin.val h
    simp [spareID,zeroId] at hV
  have hsq : 0<(spareSize k H g j)^2 := pow_pos hρ.1 _
  have hχbound : ((spareSize k H g j)^2)⁻¹≤128/127 := by
    rw [←one_div,div_le_iff₀ hsq]
    linarith [hρ.2.1]
  have hsp : ip (fS k H) (col k H g j)=spareSize k H g j := axis_left _ _
  have hzero : ip (f0 k H) (col k H g j)=0 := axis_left _ _
  have hstar : ip (fStar k H) (col k H g j)=sampleLength (1/16) g j :=
    (axis_left _ _).trans (first_coord k H g j)
  have hzero' : ip (col k H g j) (f0 k H)=0 := (real_inner_comm _ _).trans hzero
  have hstar' : ip (col k H g j) (fStar k H)=sampleLength (1/16) g j := (real_inner_comm _ _).trans hstar
  simp only [ell,impulse,chi,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hsp,hzero,hstar,hzero',hstar',unit hk]
  simp only [fS,f0,fStar,axis_pair]
  simp [hS,hρ.1.ne',hχbound,hsq.le,add_comm]
  constructor
  · rw [←inv_pow]; ring
  · ring
end
end ColdStartV13.VisitTerminalPhysicalFrame
#print axioms ColdStartV13.VisitTerminalPhysicalFrame.coords
