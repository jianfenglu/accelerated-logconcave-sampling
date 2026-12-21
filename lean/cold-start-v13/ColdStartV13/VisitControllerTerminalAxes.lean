import ColdStartV13.VisitTerminalInterpolationRank
import ColdStartV13.VisitGaussianSupply

/-! Attach the terminal interpolation to the controller's actual
generated coefficients and its tagged position Gaussian. The terminal
physical projection array is an input; this module introduces no hidden
read or new sampled controller coordinate. -/
namespace ColdStartV13.VisitControllerTerminalAxes
open Real InnerProductSpace ContinuousLinearMap WithLp Finset
open ColdStartV13.VisitTerminalInterpolationGeometry ColdStartV13.VisitTerminalInterpolationRank
open ColdStartV13.VisitGaussianSupply ColdStartV13.VisitController
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitProjectionWeights ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitGaussianDirection
open scoped RealInnerProductSpace
noncomputable section

abbrev TerminalSlot (p H : ℕ) := Option (Fin (actualCount p H))
abbrev Coeff (p H : ℕ) := EuclideanSpace ℝ (TerminalSlot p H)

def firstSlot (p H : ℕ) : Fin (actualCount p H) := ⟨0,by unfold actualCount; omega⟩

theorem firstSlot_ne_spare (p H : ℕ) : firstSlot p H ≠ spareID p H := by
  intro h
  have hh := congrArg Fin.val h
  change 0 = (physicalWeights p H).length+1 at hh
  omega

theorem initialDirection_eq (p H : ℕ) (g₁ g₂ : ℝ) :
    actualDirection p H g₁ g₂ (firstSlot p H) = sampleLength (1/16) g₁ g₂ := by
  unfold actualDirection actualWeights firstSlot projectionDirection
  rfl

def terminalColumn (p H : ℕ) (g₁ g₂ : ℝ) : Coeff p H :=
  toLp 2 (fun i : TerminalSlot p H => i.elim 0 (actualDirection p H g₁ g₂))

theorem terminalColumn_inner_self {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    ⟪terminalColumn p H g₁ g₂,terminalColumn p H g₁ g₂⟫ = 1 := by
  rw [PiLp.inner_apply,Fintype.sum_option]
  change ⟪(0:ℝ),(0:ℝ)⟫+∑ i : Fin (actualCount p H),
    ⟪actualDirection p H g₁ g₂ i,actualDirection p H g₁ g₂ i⟫ = 1
  rw [inner_zero_left,zero_add]
  simp only [RCLike.inner_apply,conj_trivial,←pow_two]
  exact actualDirection_unit_sum hp H g₁ g₂

def slotAxis {p H : ℕ} (i : TerminalSlot p H) : Coeff p H := EuclideanSpace.single i 1

theorem inner_axis_right {p H : ℕ} (e : Coeff p H) (i : TerminalSlot p H) :
    ⟪e,slotAxis i⟫ = e i := by
  rw [slotAxis,EuclideanSpace.inner_single_right]
  simp

theorem inner_axis_axis {p H : ℕ} (i j : TerminalSlot p H) :
    ⟪slotAxis i,slotAxis j⟫ = if j=i then 1 else 0 := by
  rw [inner_axis_right,slotAxis,PiLp.single_apply]

def actualTerminalGeometry {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) : Geometry (Coeff p H) where
  e := terminalColumn p H g₁ g₂
  fS := slotAxis (some (spareID p H))
  f0 := slotAxis none
  fX := slotAxis (some (firstSlot p H))
  eUnit := terminalColumn_inner_self hp H g₁ g₂
  sUnit := by rw [inner_axis_axis,ite_eq_left rfl]
  zUnit := by rw [inner_axis_axis,ite_eq_left rfl]
  xUnit := by rw [inner_axis_axis,ite_eq_left rfl]
  noZero := by rw [inner_axis_right]; rfl
  spareZero := by rw [inner_axis_axis]; simp
  spareInit := by rw [inner_axis_axis]; simp [firstSlot_ne_spare]
  zeroInit := by rw [inner_axis_axis]; simp
  sparePos := by
    rw [inner_axis_right]
    exact (spareSize_budget hp H g₁ g₂).1
  spareBound := by
    rw [inner_axis_right]
    exact (spareSize_budget hp H g₁ g₂).2.1

theorem terminal_ρ_exact {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    ρ (actualTerminalGeometry hp H g₁ g₂) = spareSize p H g₁ g₂ := by
  unfold ρ
  rw [show (actualTerminalGeometry hp H g₁ g₂).fS = slotAxis (some (spareID p H)) from rfl,
    inner_axis_right]
  rfl

theorem terminal_s_exact {p : ℕ} (hp : 1 ≤ p) (H : ℕ) (g₁ g₂ : ℝ) :
    s (actualTerminalGeometry hp H g₁ g₂) = sampleLength (1/16) g₁ g₂ := by
  unfold s
  rw [show (actualTerminalGeometry hp H g₁ g₂).fX = slotAxis (some (firstSlot p H)) from rfl,
    inner_axis_right]
  exact initialDirection_eq p H g₁ g₂

def terminalRows (p H d t : ℕ) (projected : ArraySpace (actualCount p H) d)
    (ω : Realization d) (i : TerminalSlot p H) (j : Fin d) : ℝ :=
  i.elim ((source ω).step p t |>.position j) (fun k => projected (k,j))

def readRowsLin {p H d : ℕ} (t : ℕ) (projected : ArraySpace (actualCount p H) d)
    (ω : Realization d) : Coeff p H →ₗ[ℝ] Space d where
  toFun := fun e => toLp 2 (fun i => ∑ k, e k*terminalRows p H d t projected ω k i)
  map_add' x y := by
    ext i
    change (∑ k : TerminalSlot p H, (x k+y k)*terminalRows p H d t projected ω k i) =
      (∑ k : TerminalSlot p H, x k*terminalRows p H d t projected ω k i) +
      ∑ k : TerminalSlot p H, y k*terminalRows p H d t projected ω k i
    simp only [add_mul,sum_add_distrib]
  map_smul' c x := by
    ext i
    change (∑ k : TerminalSlot p H, (c*x k)*terminalRows p H d t projected ω k i) =
      c*∑ k : TerminalSlot p H, x k*terminalRows p H d t projected ω k i
    simp only [mul_assoc,mul_sum]

def readRows {p H d : ℕ} (t : ℕ) (projected : ArraySpace (actualCount p H) d)
    (ω : Realization d) : Coeff p H →L[ℝ] Space d :=
  (readRowsLin t projected ω).toContinuousLinearMap

theorem readRows_axis {p H d : ℕ} (t : ℕ) (projected : ArraySpace (actualCount p H) d)
    (ω : Realization d) (i : TerminalSlot p H) (j : Fin d) :
    readRows t projected ω (slotAxis i) j = terminalRows p H d t projected ω i j := by
  change (∑ k : TerminalSlot p H, (slotAxis i) k*terminalRows p H d t projected ω k j) = _
  classical
  simp only [slotAxis,PiLp.single_apply,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]

theorem readRows_actualImpulse {p H d : ℕ} (t : ℕ) (g₁ g₂ : ℝ)
    (projected : ArraySpace (actualCount p H) d) (ω : Realization d) :
    readRows t projected ω (terminalColumn p H g₁ g₂) =
      (lift (actualDirection p H g₁ g₂)).adjoint projected := by
  ext i
  rw [adjoint_apply_coord]
  change (∑ k : TerminalSlot p H, (terminalColumn p H g₁ g₂) k *
    terminalRows p H d t projected ω k i) = _
  rw [Fintype.sum_option]
  change 0*((source ω).step p t).position i +
      (∑ k : Fin (actualCount p H), actualDirection p H g₁ g₂ k*projected (k,i)) = _
  rw [zero_mul,zero_add]

theorem readRows_position_axis {p H d : ℕ} (t : ℕ) (projected : ArraySpace (actualCount p H) d)
    (ω : Realization d) :
    readRows t projected ω (slotAxis none) = toLp 2 ((source ω).step p t).position := by
  ext i
  rw [readRows_axis]
  rfl

theorem actual_terminal_interp_keeps_N {p d : ℕ} (hp : 1 ≤ p) (H t : ℕ) (g₁ g₂ v : ℝ)
    (projected : ArraySpace (actualCount p H) d) (ω : Realization d) (G : Space d) :
    let g := actualTerminalGeometry hp H g₁ g₂
    readAfterLift g (readRows t projected ω) v G (n g) = readRows t projected ω (n g) :=
  readAfterLift_keeps_orthogonal _ _ _ _ (ell_n _)

end
end ColdStartV13.VisitControllerTerminalAxes
open ColdStartV13.VisitControllerTerminalAxes
#print axioms terminal_ρ_exact
#print axioms terminal_s_exact
#print axioms readRows_actualImpulse
#print axioms readRows_position_axis
#print axioms actual_terminal_interp_keeps_N
