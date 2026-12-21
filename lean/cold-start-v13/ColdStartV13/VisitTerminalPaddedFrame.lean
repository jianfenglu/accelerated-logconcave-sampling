import ColdStartV13.VisitTerminalFrameRMS
import ColdStartV13.VisitReducedArrayGainGeometry
namespace ColdStartV13.VisitTerminalPaddedFrame
open Real WithLp
open ColdStartV13.VisitSubarrayCoordinates ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitOuterArithmetic
noncomputable section
abbrev C (m : ℕ) := EuclideanSpace ℝ (Option (Fin (m+1)))
local notation "ip" => inner ℝ
def act {m : ℕ} (η : Fin m→ℝ) : C m := toLp 2 (fun i=>i.elim 0 (spareCompletion η))
def rho {m : ℕ} (η : Fin m→ℝ) := spareCompletion η (Fin.last m)
def ax {m : ℕ} (i : Option (Fin (m+1))) : C m := EuclideanSpace.single i 1
def sp (m : ℕ) : C m := ax (some (Fin.last m))
def gs (m : ℕ) : C m := ax none
def init {m : ℕ} (j : Fin m) : C m := ax (some j.castSucc)
def ldir {m : ℕ} (η : Fin m→ℝ) := (rho η)⁻¹ • sp m-gs m
def ncol {m : ℕ} (η : Fin m→ℝ) (i : Fin m) := η i • (act η+gs m)-init i
theorem axes {m : ℕ} (a b : Option (Fin (m+1))) : ip (ax a) (ax b)=if a=b then 1 else 0 := by
  rw [ax,EuclideanSpace.inner_single_left]
  simp only [map_one,one_mul]
  exact PiLp.single_apply 2 ℝ b 1 a
theorem unit {m : ℕ} (η : Fin m→ℝ) (hm : ∑i,(η i)^2≤1/128) : ip (act η) (act η)=1 := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  change inner ℝ (0:ℝ) 0+∑ i, inner ℝ (spareCompletion η i) (spareCompletion η i)=1
  simpa [Real.inner_apply,←pow_two] using spareCompletion_unit η (hm.trans (by norm_num))
theorem rho_price {m : ℕ} (η : Fin m→ℝ) (hm : ∑i,(η i)^2≤1/128) :
    0<rho η ∧ 127/128≤(rho η)^2 ∧ (rho η)^2≤1 := by
  have hs : 0<1-∑i,(η i)^2 := by linarith
  simp only [rho,spareCompletion,Fin.snoc_last]
  rw [Real.sq_sqrt hs.le]
  have h0 := Finset.sum_nonneg (fun i (_:i∈(Finset.univ : Finset (Fin m)))=>sq_nonneg (η i))
  exact ⟨sqrt_pos.2 hs,by linarith,by linarith⟩
theorem axread {m : ℕ} (i : Option (Fin (m+1))) (z : C m) : ip (ax i) z = z i := by
  simp [ax,EuclideanSpace.inner_single_left]
theorem dirs {m : ℕ} (η : Fin m→ℝ) (i : Fin m) (hm : ∑j,(η j)^2≤1/128) :
    let b := (rho η)⁻¹
    let e := act η
    let l := ldir η
    let n := ncol η i
    ip e e=1 ∧ ip l l=1+b^2 ∧ ip l e=1 ∧ ip l n=0 ∧ ip e n=0 ∧ ip n n=1 ∧
      0≤b^2 ∧ b^2≤128/127 := by
  dsimp only
  have hρ := rho_price η hm
  have hS : Fin.last m≠i.castSucc := (Fin.ne_of_gt i.castSucc_lt_last)
  have h1 : ip (sp m) (act η)=rho η := axread _ _
  have h2 : ip (gs m) (act η)=0 := axread _ _
  have h3 : ip (init i) (act η)=η i := by
    rw [init,axread]; change spareCompletion η i.castSucc=η i
    exact Fin.snoc_castSucc _ _ i
  have h2' : ip (act η) (gs m)=0 := (real_inner_comm _ _).trans h2
  have h3' : ip (act η) (init i)=η i := (real_inner_comm _ _).trans h3
  have hχ : (rho η)⁻¹^2≤128/127 := by
    rw [inv_pow,←one_div,div_le_iff₀ (pow_pos hρ.1 _)]
    linarith [hρ.2.1]
  simp only [ldir,ncol,inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,h1,h2,h3,h2',h3',unit η hm]
  simp only [sp,gs,init,axes]
  simp [hS,hρ.1.ne',add_comm]
  refine ⟨by ring, ?_⟩
  exact ⟨by ring, sq_nonneg _, by simpa only [inv_pow] using hχ⟩
theorem original {k : ℕ} (hk : 1≤k) (H nw : ℕ) (g j : ℝ) :
    let η := paddedCoeff k H nw g j
    let i : Fin (paddedRows k H nw g j).length := ⟨0,by simp [paddedRows]⟩
    η i=sampleLength (1/16) g j ∧ ip (act η) (act η)=1 ∧
    ip (ncol η i) (ncol η i)=1 ∧ ip (act η) (ncol η i)=0 ∧ ((rho η)⁻¹)^2≤128/127 := by
  intro η i
  have h := dirs η i (paddedCoeff_mass _ _ _ hk _ _)
  exact ⟨paddedCoeff_initial _ _ _ _ _,h.1,h.2.2.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.2.2⟩
end
end ColdStartV13.VisitTerminalPaddedFrame
#print axioms ColdStartV13.VisitTerminalPaddedFrame.original
