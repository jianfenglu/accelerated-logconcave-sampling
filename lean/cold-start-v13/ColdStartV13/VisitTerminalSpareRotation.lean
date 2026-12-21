import ColdStartV13.VisitTerminalJointFactor
import Mathlib.Tactic.Module
namespace ColdStartV13.VisitTerminalSpareRotation
open Real ColdStartV13.VisitTerminalRankLift
noncomputable section
def t (p : ℝ) := (√(1+p))⁻¹
def r (p b : ℝ) := √((eig p (b^2))^2+(t p)^2)
def u (p b : ℝ) := 1+rk p (b^2)*b^2
def v (p b : ℝ) := -rk p (b^2)*b
def w (p b : ℝ) := 1+rk p (b^2)
theorem numeric {b p : ℝ} (hp : b^2<p) :
    let T := t p
    let r₀ := r p b
    let eigval := eig p (b^2)
    let U := u p b
    let V := v p b
    let W := w p b
    (0<T ∧ 0<r₀ ∧ r₀^2=eigval^2+T^2 ∧ r₀^2+(b*T)^2=1) ∧
    (U^2+V^2=r₀^2 ∧ V*(U+W)=b*T^2 ∧ U*b-V=b*eigval ∧ U*W-V^2=eigval ∧ -V*b-U= -1) := by
  dsimp only
  have hb : 0≤b^2 := sq_nonneg _
  have hp₀ : 0<p := by linarith
  have hD : 0<1+p := by linarith
  have hC : 0<1+b^2 := by positivity
  have hT : 0<t p := inv_pos.2 (sqrt_pos.2 hD)
  have hT2 : (t p)^2=(1+p)⁻¹ := by rw [t,inv_pow,sq_sqrt hD.le]
  have he := eig_sq hb hp
  have hR : 0<r p b := sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hT))
  have hR2 : (r p b)^2=(eig p (b^2))^2+(t p)^2 := sq_sqrt (by positivity)
  have hsum : (r p b)^2+(b*t p)^2=1 := by rw [hR2,he,mul_pow,hT2]; field_simp; ring
  have hstep := (coeffs hb hp).1
  rw [←hT2] at hstep
  have hl : 1+rk p (b^2)*(1+b^2)=eig p (b^2) := by unfold rk; field_simp; ring
  refine ⟨⟨hT,hR,hR2,hsum⟩,?_⟩
  unfold u v w
  constructor
  · linear_combination b^2*hstep - hsum
  constructor
  · linear_combination -b*hstep
  constructor
  · linear_combination b*hl
  constructor
  · linear_combination hl
  · ring
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def upperSpare (p b : ℝ) (S G₀ G : E) := u p b • S + v p b • G₀ + (b*t p) • G
def upperLast (p b : ℝ) (S G₀ G : E) := v p b • S + w p b • G₀ - t p • G
theorem exact_rotation {b p : ℝ} (hp : b^2<p) (S G₀ G : E) :
    let U := u p b
    let V := v p b
    let T := t p
    let eigval := eig p (b^2)
    let r₀ := r p b
    let A := upperSpare p b S G₀ G
    let D := upperLast p b S G₀ G
    (U/r₀) • A+(V/r₀) • D =
      r₀ • S + (b*T) • ((T/r₀) • G₀+(eigval/r₀) • G) ∧
    (-V/r₀) • A+(U/r₀) • D = (eigval/r₀) • G₀-(T/r₀) • G := by
  intro U V T eigval r₀ A D
  obtain ⟨⟨_,hr,_,_⟩,hUV,hV,hU,hD,h0⟩ := numeric hp
  change U^2+V^2=r₀^2 at hUV
  change V*(U+w p b)=b*T^2 at hV
  change U*b-V=b*eigval at hU
  change U*w p b-V^2=eigval at hD
  change -V*b-U= -1 at h0
  change 0<r₀ at hr
  have h1 : U/r₀*U+V/r₀*V=r₀ := by field_simp; linear_combination hUV
  have h2 : U/r₀*V+V/r₀*w p b=b*T*(T/r₀) := by field_simp; linear_combination hV
  have h3 : U/r₀*(b*T)-V/r₀*T=b*T*(eigval/r₀) := by field_simp; linear_combination T*hU
  have h4 : -V/r₀*U+U/r₀*V=0 := by ring
  have h5 : -V/r₀*V+U/r₀*w p b=eigval/r₀ := by field_simp; linear_combination hD
  have h6 : -V/r₀*(b*T)-U/r₀*T= -(T/r₀) := by field_simp; linear_combination T*h0
  change ((U/r₀) • (U • S+V • G₀+(b*T) • G) + (V/r₀) • (V • S+w p b • G₀-T • G)=_) ∧
    ((-V/r₀) • (U • S+V • G₀+(b*T) • G)+(U/r₀) • (V • S+w p b • G₀-T • G)=_)
  constructor
  · calc
      _=(U/r₀*U+V/r₀*V) • S+(U/r₀*V+V/r₀*w p b) • G₀+(U/r₀*(b*T)-V/r₀*T) • G := by module
      _=_ := by rw [h1,h2,h3,smul_add,smul_smul,smul_smul]; abel
  · calc
      _=(-V/r₀*U+U/r₀*V) • S+(-V/r₀*V+U/r₀*w p b) • G₀+(-V/r₀*(b*T)-U/r₀*T) • G := by module
      _=_ := by rw [h4,h5,h6]; simp [sub_eq_add_neg]
end
end ColdStartV13.VisitTerminalSpareRotation
#print axioms ColdStartV13.VisitTerminalSpareRotation.exact_rotation
