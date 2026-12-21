import ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope
import ColdStartV13.VisitStackAuxiliaryBPDirectionBudget
import ColdStartV13.VisitStackAuxiliaryBPRootLocalEnergy
import ColdStartV13.VisitStackAuxiliaryBPActualGeometryPrice
import ColdStartV13.VisitTerminalRoughLagCard
import ColdStartV13.VisitTerminalArrayNorm

namespace ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedGeometry
open ContinuousLinearMap InnerProductSpace
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitNativeTraceRead (peek)
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice (Data)
open ColdStartV13.VisitTerminalAllNodeTape (N)
open ColdStartV13.VisitTerminalAllLabels (slot)
open ColdStartV13.VisitTerminalFullArrayPack (getRow M)
open ColdStartV13.VisitFreshPhysicalSplit (twoBlock)
open ColdStartV13.VisitStackAuxiliaryBPActualMarkedTelescope (rowRead)
open ColdStartV13.VisitStackAuxiliaryBPTrueRowPull (observed)
open ColdStartV13.VisitStackAuxiliaryBPRowVectorTest (paidInput)
open scoped RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 650000
variable {d : ℕ}
local notation "X" => Space d
local notation "B" => X×X

def posTest {n : ℕ} : X→L[ℝ]State d n :=
  ContinuousLinearMap.inl ℝ X (ArraySpace n d)

def arrayTest {n : ℕ} (W : X→L[ℝ]ArraySpace n d) : X→L[ℝ]State d n :=
  (ContinuousLinearMap.inr ℝ X (ArraySpace n d)).comp W

def vec {n : ℕ} (K : State d n→L[ℝ]ℝ) (P : X→L[ℝ]State d n) : X :=
  (toDual ℝ X).symm (K.comp P)

theorem vec_test {n : ℕ} (K : State d n→L[ℝ]ℝ) (P : X→L[ℝ]State d n) (q : X) :
    inner ℝ (vec K P) q=K (P q) := toDual_symm_apply

/-- Original fixed-p corrected-score energy. The two test covectors
use the same actual marked bank, and the only global inequalities
are the original coarse inverse and true entering-centre derivative
bounds. This is not the stronger Ω or Hstar budget. -/
theorem actual (D : Data d) :
    let h := D.H-1
    let n := M D.p h
    let T := State d n
    let A := ArraySpace n d
    let L := (1+9*((n:ℝ)+1))*(1+(1/2:ℝ))
    let R := 4*((D.k:ℝ)+1)
    ∀ (C : T≃T) (y : T) (c : N D.p h→T→X) (r : N D.p h→ℝ)
      (_hI : DifferentiableAt ℝ C.symm y) (_hInv : ‖fderiv ℝ C.symm y‖≤L)
      (_hc : ∀i,DifferentiableAt ℝ (c i) (C.symm y))
      (_hcR : ∀i,‖fderiv ℝ (c i) (C.symm y)‖≤R)
      (_hr₀ : ∀i,0<r i) (_hr₁ : ∀i,r i≤1)
      (W : X→L[ℝ]A) (_hW : ‖W‖≤1)
      (K : T→L[ℝ]ℝ) (m₀ : V (Bool×Fin d)) (m : N D.p h→V (Option Bool×Fin d)),
    let R₀ := getRow (p:=D.p) (h:=h) (d:=d) none
    let A₀ := fderiv ℝ (observed C Prod.fst R₀) y
    let A := fun i=>fderiv ℝ (observed C (c i) (rowRead i)) y
    let δ := vec K posTest
    let e := vec K (arrayTest W)
    (∀v,K v=inner ℝ m₀ (twoBlock (A₀ v))+∑i,inner ℝ (m i) (paidInput (r i) (A i v))) →
    ‖δ‖^2+‖e‖^2≤(D.q⁻¹)^23*(‖m₀‖^2+∑i,‖m i‖^2) := by
  intro h n T A L R C y c r hI hInv hc hcR hr₀ hr₁ W hW K m₀ m R₀ A₀ O δ e hMark
  let G := 3*max 1 (R*L)
  have hR : 1≤R := by
    have hk : (0:ℝ)≤D.k := Nat.cast_nonneg _
    dsimp [R]
    linarith
  have hR₀ : ‖R₀‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖peek (slot (p:=D.p) (h:=h) none) x‖≤1*‖x‖
    rw [one_mul]
    exact VisitTerminalArrayNorm.rd (slot (p:=D.p) (h:=h) none) x
  have hP (i : N D.p h) : ‖rowRead (d:=d) i‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change max ‖peek (slot (some (.inl i))) x‖ ‖peek (slot (some (.inr i))) x‖≤1*‖x‖
    rw [one_mul]
    exact max_le (VisitTerminalArrayNorm.rd _ x) (VisitTerminalArrayNorm.rd _ x)
  have hQ₀ : ‖(posTest : X→L[ℝ]T)‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖((q,0):X×A)‖≤1*‖q‖
    simp
  have hQ₁ : ‖arrayTest W‖≤1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    change ‖((0,W q):X×A)‖≤1*‖q‖
    rw [one_mul]
    change max ‖(0:X)‖ ‖W q‖≤‖q‖
    rw [norm_zero,max_eq_right (norm_nonneg (W q))]
    exact (W.le_opNorm q).trans ((mul_le_mul_of_nonneg_right hW (norm_nonneg q)).trans_eq (one_mul _))
  let P₀ := fun Q : X→L[ℝ]T=>(twoBlock (ι:=Fin d)).comp (A₀.comp Q)
  let P := fun (Q : X→L[ℝ]T) (i : N D.p h)=>(paidInput (r i)).comp ((O i).comp Q)
  have hP₀ (Q : X→L[ℝ]T) (hQ : ‖Q‖≤1) : ‖P₀ Q‖≤G := by
    have h := VisitStackAuxiliaryBPDirectionBudget.root_budget C Prod.fst R₀ hR₀ y hI
      differentiableAt_fst hInv
      (show ‖fderiv ℝ (Prod.fst : T→X) (C.symm y)‖≤R from by
        have hFd : HasFDerivAt (Prod.fst : T→X) (ContinuousLinearMap.fst ℝ X A) (C.symm y) :=
          hasFDerivAt_fst (𝕜:=ℝ) (p:=C.symm y)
        calc
          ‖fderiv ℝ (Prod.fst : T→X) (C.symm y)‖ = ‖ContinuousLinearMap.fst ℝ X A‖ :=
            congrArg (fun F : T→L[ℝ]X=>‖F‖) hFd.fderiv
          _ ≤ R := (ContinuousLinearMap.norm_fst_le ℝ X A).trans hR) Q hQ
    exact h
  have hPL (Q : X→L[ℝ]T) (hQ : ‖Q‖≤1) (i : N D.p h) : ‖P Q i‖≤G :=
    VisitStackAuxiliaryBPDirectionBudget.local_budget C (c i) (rowRead i) (hP i) y hI
      (hc i) (hr₀ i) (hr₁ i) hInv (hcR i) Q hQ
  have hTest (Q : X→L[ℝ]T) (q : X) :
      inner ℝ (vec K Q) q = inner ℝ m₀ (P₀ Q q)+∑i,inner ℝ (m i) (P Q i q) :=
    (vec_test K Q q).trans (hMark (Q q))
  have hBudget (Q : X→L[ℝ]T) (hQ : ‖Q‖≤1) :
      ‖P₀ Q‖^2+∑i,‖P Q i‖^2≤(Fintype.card (Option (N D.p h)):ℝ)*G^2 := by
    calc
      _ ≤ G^2+∑_ : N D.p h,G^2 :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hP₀ Q hQ) 2)
          (Finset.sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (hPL Q hQ i) 2))
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_option,Nat.cast_add,Nat.cast_one]
                  ring
  have hN := (VisitTerminalRoughLagCard.actual D).1
  have ha := (VisitTerminalRoughLagCard.actual D).2.1
  have hnum := VisitStackAuxiliaryBPActualGeometryPrice.actual
    (VisitStackAuxiliaryBPActualGeometryPrice.qInv_ge_sixteen D)
    (Nat.cast_nonneg n) hN (Nat.cast_nonneg D.k) (VisitStackAuxiliaryBPActualGeometryPrice.k_le_qInv D)
    (Nat.cast_nonneg (Fintype.card (Option (N D.p h)))) ha
  have hTotal : (‖P₀ posTest‖^2+∑i,‖P posTest i‖^2)+
      (‖P₀ (arrayTest W)‖^2+∑i,‖P (arrayTest W) i‖^2)≤(D.q⁻¹)^23 := by
    refine (add_le_add (hBudget posTest hQ₀) (hBudget (arrayTest W) hQ₁)).trans ?_
    change ((Fintype.card (Option (N D.p h)):ℝ)*G^2)+
      ((Fintype.card (Option (N D.p h)):ℝ)*G^2)≤_
    change 2*(Fintype.card (Option (N D.p h)):ℝ)*G^2≤_ at hnum
    linarith only [hnum]
  exact VisitStackAuxiliaryBPRootLocalEnergy.pair (P₀ posTest) (P₀ (arrayTest W))
    (P posTest) (P (arrayTest W)) m₀ m δ e (hTest posTest) (hTest (arrayTest W)) hTotal

end
end ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedGeometry
#print axioms ColdStartV13.VisitStackAuxiliaryBPOriginalMarkedGeometry.actual
