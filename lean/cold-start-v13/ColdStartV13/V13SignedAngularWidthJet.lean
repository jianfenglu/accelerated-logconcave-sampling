import ColdStartV13.V13SignedAngularSource
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularChart
open ColdStartV13.VisitShift ColdStartV13.VisitGrid

namespace ColdStartV13.SignedAngularWidthJet
noncomputable section

private theorem signedAngle_hasDerivAt (ψ z : ℝ) :
    HasDerivAt (signedAngle ψ) (-ψ) z := by
  have hz := (hasDerivAt_const z (1/2:ℝ)).sub (hasDerivAt_id z)
  change HasDerivAt (fun u : ℝ => ψ*(1/2-u)) (-ψ) z
  simpa only [Pi.sub_apply,id_eq,zero_sub,mul_neg,mul_one] using hz.const_mul ψ

def squareWidth (t ψ z : ℝ) (u : UnitInterval) : ℝ :=
  1 - (t*horizRamp (u:ℝ))^2 - (signedAngle ψ z * vertRamp (u:ℝ))^2

def widthFirst (r t ψ z : ℝ) (u : UnitInterval) : ℝ :=
  (r*ψ*signedAngle ψ z*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ z u)

private theorem squareWidth_eq (t ψ z : ℝ) (u : UnitInterval) :
    squareWidth t ψ z u = 1-(orderedGain t (signedAngle ψ z) false u)^2-
      (orderedGain t (signedAngle ψ z) true u)^2 := rfl

private theorem squareWidth_pos {t ψ z : ℝ} (hDisk : t^2+(signedAngle ψ z)^2<1)
    (u : UnitInterval) : 0<squareWidth t ψ z u := by
  rw [squareWidth_eq]
  obtain ⟨h₁,h₂⟩ := orderedGain_sq_le t (signedAngle ψ z) u
  linarith

private theorem squareWidth_hasDerivAt (t ψ z : ℝ) (u : UnitInterval) :
    HasDerivAt (fun v => squareWidth t ψ v u)
      (2*ψ*signedAngle ψ z*(vertRamp (u:ℝ))^2) z := by
  have h := (hasDerivAt_const z (1-(t*horizRamp (u:ℝ))^2)).sub
    (((signedAngle_hasDerivAt ψ z).mul_const (vertRamp (u:ℝ))).pow 2)
  convert h using 1
  all_goals first | rfl | ring

/-- Exact pure-z derivative of the physical positive source width, not
of a frozen surrogate. -/
theorem width_hasDerivAt (r : ℝ) {t ψ z : ℝ}
    (hDisk : t^2+(signedAngle ψ z)^2<1) (u : UnitInterval) :
    HasDerivAt (fun v => width r t (signedAngle ψ v) u) (widthFirst r t ψ z u) z := by
  have hp := squareWidth_pos hDisk u
  have h := ((squareWidth_hasDerivAt t ψ z u).sqrt hp.ne').const_mul r
  convert h using 1
  · rfl
  · unfold widthFirst
    have hn := (Real.sqrt_pos.2 hp).ne'
    field_simp

@[simp] theorem widthFirst_half (r t ψ : ℝ) (u : UnitInterval) :
    widthFirst r t ψ (1/2) u = 0 := by simp [widthFirst,signedAngle]

/-- At zero angle the radius contribution to the first force jet
vanishes. The exact second width mark remains nonzero. -/
theorem widthFirst_hasDerivAt_half (r : ℝ) {t : ℝ} (ht : t^2<1)
    (ψ : ℝ) (u : UnitInterval) :
    HasDerivAt (fun z => widthFirst r t ψ z u)
      (-(r*ψ^2*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ (1/2) u)) (1/2) := by
  let z : ℝ := 1/2
  have hθ : signedAngle ψ z = 0 := by simp [z,signedAngle]
  have hDisk : t^2+(signedAngle ψ z)^2<1 := by simpa [hθ] using ht
  have hp := squareWidth_pos hDisk u
  have h₀ := ((signedAngle_hasDerivAt ψ z).const_mul (r*ψ)).mul_const ((vertRamp (u:ℝ))^2)
  have h₁ := (squareWidth_hasDerivAt t ψ z u).sqrt hp.ne'
  have h := h₀.div h₁ (Real.sqrt_pos.2 hp).ne'
  change HasDerivAt (fun v => widthFirst r t ψ v u)
    (-(r*ψ^2*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ z u)) z
  convert h using 1
  · rfl
  · have hn := (Real.sqrt_pos.2 hp).ne'
    rw [hθ]
    simp only [mul_zero,zero_mul,zero_div,sub_zero]
    field_simp

/-- The second width mark is dimension-free and consumes precisely one
inverse frozen radial scale. -/
theorem width_second_half_abs_le {r t : ℝ} (hr : 0<r) (hr1 : r≤1) (ht : t^2<1)
    (ψ : ℝ) (u : UnitInterval) :
    |-(r*ψ^2*(vertRamp (u:ℝ))^2)/Real.sqrt (squareWidth t ψ (1/2) u)| ≤
      r*ψ^2/radial t 0 := by
  have hθ : signedAngle ψ (1/2) = 0 := by simp [signedAngle]
  have ht0 : t^2+(0:ℝ)^2<1 := by simpa using ht
  obtain ⟨hpos,hlo,_⟩ := width_bounds hr hr1 ht0 u
  have hρ : 0<radial t 0 := pos_of_mul_pos_right hpos hr.le
  have hW : radial t 0 ≤ Real.sqrt (squareWidth t ψ (1/2) u) := by
    apply le_of_mul_le_mul_left _ hr
    change r * radial t 0 ≤ r * Real.sqrt
      (1-(orderedGain t 0 false u)^2-(orderedGain t 0 true u)^2) at hlo
    simpa only [squareWidth_eq,hθ] using hlo
  have hpos' := hρ.trans_le hW
  have hV : (vertRamp (u:ℝ))^2≤1 := pow_le_one₀ (ramp_bounds u).1 (ramp_bounds u).2.1
  rw [abs_div,abs_neg,abs_of_nonneg (by positivity : 0≤r*ψ^2*(vertRamp (u:ℝ))^2),
    abs_of_pos hpos']
  exact (div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hV (by positivity : 0≤r*ψ^2)).trans_eq (mul_one _))
    hpos'.le).trans (div_le_div_of_nonneg_left (by positivity) hρ hW)

end
end ColdStartV13.SignedAngularWidthJet

#print axioms ColdStartV13.SignedAngularWidthJet.width_hasDerivAt
#print axioms ColdStartV13.SignedAngularWidthJet.widthFirst_hasDerivAt_half
#print axioms ColdStartV13.SignedAngularWidthJet.width_second_half_abs_le
