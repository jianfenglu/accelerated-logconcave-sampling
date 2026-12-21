import ColdStartV13.V0903PhysicalTimeFrame
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace ColdStartV13.V0903TimeWindow
open Real MeasureTheory ProbabilityTheory
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (C act ncol)
noncomputable section
variable {m d : ℕ}
local notation "X" => Space d

def window (u : ℝ) (x y : X) : ℝ :=
  (((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X) *
    u^(-(Module.finrank ℝ X : ℝ)/2) * exp (-‖x-y‖^2/(2*u))

def clockScore (u du : ℝ) (x dx y : X) : ℝ :=
  -inner ℝ (x-y) dx/u+‖x-y‖^2*du/(2*u^2)+(-(Module.finrank ℝ X:ℝ)/2)*du/u

theorem window_derivative {u : ℝ→ℝ} {x : ℝ→X} {s du : ℝ} {dx : X}
    (hu : HasDerivAt u du s) (hx : HasDerivAt x dx s) (hp : 0<u s) (y : X) :
    HasDerivAt (fun t=>window (u t) (x t) y)
      (window (u s) (x s) y*clockScore (u s) du (x s) dx y) s := by
  let k := -(Module.finrank ℝ X : ℝ)/2
  let C := ((sqrt (2*Real.pi))⁻¹)^Module.finrank ℝ X
  let W := fun t=>exp (-‖x t-y‖^2/(2*u t))
  let R := -inner ℝ (x s-y) dx/(u s)+‖x s-y‖^2*du/(2*(u s)^2)
  have hN := (hx.sub_const y).norm_sq
  have hw : HasDerivAt W (W s*R) s := by
    have h := (hN.neg.div (hu.const_mul 2) (mul_ne_zero (by norm_num) hp.ne')).exp
    apply h.congr_deriv
    dsimp only [W,R,Pi.div_apply,Pi.neg_apply,Function.comp_apply]
    field_simp [hp.ne']; ring
  have hm : HasDerivAt (fun t=>(u t)^k) (du*k*(u s)^(k-1)) s := hu.rpow_const (Or.inl hp.ne')
  convert (hm.const_mul C).mul hw using 1
  · rfl
  · dsimp only [window,clockScore,R,W,k,C]; rw [rpow_sub hp,rpow_one]; ring

/-- Differentiate the exact two-Gaussian old-array integrand for both
terminal laws. The (time-varying) first variance and its determinant term
are retained; the second variance is fixed. Setting c=1, base=0 gives
the N row, setting c=1/2, base=Y gives the true sheared position. -/
theorem clock (η : ℝ→Fin m→ℝ) (i : Fin m) (s β c : ℝ) (base y o : X)
    (B : C m→L[ℝ]X)
    (hη : ∀j,DifferentiableAt ℝ (fun t=>η t j) s) (hm : ∑j,(η s j)^2<1)
    (hb : β^2<1) (hc : 0<c*η s i) :
    let e := fun t=>act (η t)
    let n := fun t=>ncol (η t) i
    let u := fun t=>(c*η t i)^2
    let a := fun t=>base+c • B (n t)
    let w := fun t=>β • B (e t)
    let v := 1-β^2
    let F := fun t=>window (u t) (a t) y*window v (w t) o
    let du := 2*(c*η s i)*(c*deriv (fun t=>η t i) s)
    HasDerivAt F (F s*(clockScore (u s) du (a s) (c • B (deriv n s)) y+
      clockScore v 0 (w s) (β • B (deriv e s)) o)) s := by
  intro e n u a w v F du
  obtain ⟨he,hn,_,_⟩ := V0903PhysicalTimeFrame.jets η i hη hm
  have hU : HasDerivAt u du s := by
    apply (((hη i).hasDerivAt.const_mul c).pow 2).congr_deriv
    dsimp [du]
    ring
  have hA : HasDerivAt a (c • B (deriv n s)) s :=
    ((B.hasFDerivAt.comp_hasDerivAt s hn.hasDerivAt).const_smul c).const_add base
  have hW : HasDerivAt w (β • B (deriv e s)) s :=
    (B.hasFDerivAt.comp_hasDerivAt s he.hasDerivAt).const_smul β
  have h₀ := window_derivative hU hA (sq_pos_of_pos hc) y
  have h₁ := window_derivative (hasDerivAt_const s v) hW (sub_pos.mpr hb) o
  exact (h₀.mul h₁).congr_deriv (by dsimp [F]; ring)

end
end ColdStartV13.V0903TimeWindow
#print axioms ColdStartV13.V0903TimeWindow.clock
