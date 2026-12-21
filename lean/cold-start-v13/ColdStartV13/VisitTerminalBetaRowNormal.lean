import ColdStartV13.VisitTerminalBetaReadVelocity
import ColdStartV13.VisitTerminalSpatialMotion

namespace ColdStartV13.VisitTerminalBetaRowNormal
open Real MeasureTheory
open ColdStartV13.VisitTerminalReadGeometry ColdStartV13.VisitTerminalSpatialMotion
open ColdStartV13.VisitTerminalBetaReadVelocity
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalJointFactor
noncomputable section
variable {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
local notation "ip" => inner ℝ

/-- Full orthonormal physical row on the beta path. Only the independent
fresh coordinate fills unused variance. -/
def betaPath (e d₀ : C) (b : ℝ) : C×ℝ :=
    let a:=row e d₀ b
    (a,√(1-ip a a))

def betaSpeed (e d₀ : C) (b : ℝ) : C×ℝ :=
    let a:=row e d₀ b
    let da:=e-(1+(b^2)⁻¹) • d₀
    (da,-ip da a/√(1-ip a a))

theorem derivative (e d₀ : C) {b : ℝ} (hb : b≠0) (hV : 0<1-ip (row e d₀ b) (row e d₀ b)) :
    HasDerivAt (betaPath e d₀) (betaSpeed e d₀ b) b := by
  have h := row_derivative e d₀ hb
  let a := row e d₀ b
  let da := e-(1+(b^2)⁻¹) • d₀
  have h₂ : HasDerivAt (fun t=>1-ip (row e d₀ t) (row e d₀ t))
      (-(ip a da+ip da a)) b := (HasDerivAt.inner ℝ h h).const_sub 1
  apply h.prodMk ((h₂.sqrt hV.ne').congr_deriv ?_)
  change (-(ip a da+ip da a))/(2*√(1-ip a a))=-ip da a/√(1-ip a a)
  rw [real_inner_comm a da]
  ring

theorem unit_tangent (e d₀ n : C) {b : ℝ}
    (he : ip e n=0) (hd : ip d₀ n=0)
    (hV : 0<1-ip (row e d₀ b) (row e d₀ b)) :
    let r:=betaPath e d₀ b
    let v:=betaSpeed e d₀ b
    ip2 r r=1 ∧ ip2 r (n,0)=0 ∧ ip2 v (n,0)=0 ∧ ip2 v r=0 := by
  intro r v
  let a := row e d₀ b
  let da := e-(1+(b^2)⁻¹) • d₀
  have hA : ip a n=0 := by simp [a,row,inner_add_left,real_inner_smul_left,he,hd]
  have hD : ip da n=0 := by simp [da,inner_sub_left,real_inner_smul_left,he,hd]
  have hh : 0<√(1-ip a a) := sqrt_pos.mpr hV
  refine ⟨?_,?_,?_,?_⟩
  · change ip a a+√(1-ip a a)*√(1-ip a a)=1
    rw [←pow_two,sq_sqrt hV.le]; ring
  · change ip a n+√(1-ip a a)*0=0
    rw [mul_zero,add_zero,hA]
  · change ip da n+(-ip da a/√(1-ip a a))*0=0
    rw [mul_zero,add_zero,hD]
  · change ip da a+(-ip da a/√(1-ip a a))*√(1-ip a a)=0
    rw [div_mul_cancel₀ _ hh.ne',add_neg_cancel]

/-- The normal-row path at b=β(p) is precisely the manuscript's
existing O_{1/p} read, including the positive fresh coefficient. -/
theorem exact_endpoint (l e n : C) {χ p : ℝ} (hl : ip l l=1+χ) (he : ip e e=1)
    (hle : ip l e=1) (hn : ip l n=0) (hen : ip e n=0) (hnn : ip n n=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hp : 10≤p) :
    let b:=gain p
    0<1-ip (row e (e-l) b) (row e (e-l) b) ∧
      betaPath e (e-l) b=path l e χ p (1/p) := by
  intro b
  have hp₀ : 0<p := by linarith
  have h₀ : 0≤1/p := (one_div_pos.mpr hp₀).le
  have h₁ : 1/p≤1/10 := (one_div_le_one_div_of_le (by norm_num) hp)
  have h₂ : 1/p*(p+2)≤3/2 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_iff₀ hp₀).mpr (by linarith)
  have hw : 0<1/p-χ*(1/p)^2 := usable hχ hχ₁ h₀ h₁ hp h₂
  let r := path l e χ p (1/p)
  have hR := (orthonormal l e n hl he hle hn hen hnn hχ hχ₁ h₀ h₁ hp h₂).1
  have hf : row e (e-l) b=r.1 := by
    rw [scheduled_coefficient e (e-l) hp₀]
    simp only [r,path,one_div]
  have hpos : 0<r.2 := by
    change 0<gain p*√(1/p-χ*(1/p)^2)
    exact mul_pos (sqrt_pos.mpr (div_pos hp₀ (by linarith))) (sqrt_pos.mpr hw)
  change ip r.1 r.1 + r.2*r.2=1 at hR
  have ht : 1-ip r.1 r.1 = r.2^2 := by nlinarith
  refine ⟨by rw [hf,ht];exact sq_pos_of_pos hpos,?_⟩
  change (row e (e-l) b,√(1-ip (row e (e-l) b) (row e (e-l) b)))=r
  rw [hf,ht,sqrt_sq hpos.le]
end
end ColdStartV13.VisitTerminalBetaRowNormal
#print axioms ColdStartV13.VisitTerminalBetaRowNormal.derivative
#print axioms ColdStartV13.VisitTerminalBetaRowNormal.exact_endpoint
