import ColdStartV13.VisitTerminalFixedHClock
import ColdStartV13.VisitTerminalPhysicalFrame
import Mathlib.Tactic.Module
namespace ColdStartV13.VisitTerminalReadGeometry
open Real
open ColdStartV13.VisitTerminalNoisyRow ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitTerminalJointFactor
open ColdStartV13.VisitTerminalFixedHClock ColdStartV13.VisitTerminalPhysicalFrame
noncomputable section
variable {C E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
local notation "ip" => inner ℝ
def path (l e : C) (χ p h : ℝ) : C×ℝ := (gain p • (e+h • (e-l)),noiseSD χ h p)
def speed (l e : C) (χ p h : ℝ) : C×ℝ := (gain p • (e-l),-(gain p*χ*h)/√(1/p-χ*h^2))
def ip2 (x y : C×ℝ) := ip x.1 y.1+x.2*y.2
theorem deriv_path (l e : C) {χ p h : ℝ} (hN : 0<1/p-χ*h^2) :
    HasDerivAt (path l e χ p) (speed l e χ p h) h := by
  have h' : HasDerivAt (fun s:ℝ=>1/p-χ*s^2) (-(χ*(2*h))) h := by
    convert ((hasDerivAt_const h (1/p)).sub ((hasDerivAt_id h).pow 2 |>.const_mul χ)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  have hn : HasDerivAt (noiseSD χ · p) (-(gain p*χ*h)/√(1/p-χ*h^2)) h := by
    convert (h'.sqrt hN.ne').const_mul (gain p) using 1 <;> first | rfl | ring
  have hv : HasDerivAt (fun s:ℝ=>gain p • (e+s • (e-l))) (gain p • (e-l)) h := by
    exact ((((hasDerivAt_id h).smul_const (e-l)).const_add e).const_smul (gain p)).congr_deriv (by simp)
  exact hv.prodMk hn
theorem orthonormal (l e n : C) {χ h p : ℝ} (hl : ip l l=1+χ) (he : ip e e=1)
    (hle : ip l e=1) (hn : ip l n=0) (hen : ip e n=0) (hnn : ip n n=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hh' : h≤1/10) (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    let R := path l e χ p h
    let V := speed l e χ p h
    let N := (n,(0:ℝ))
    ip2 R R=1 ∧ ip2 N N=1 ∧ ip2 R N=0 ∧ ip2 V N=0 ∧ ip2 V R=0 := by
  intro R V N
  have hpos := usable hχ hχ₁ hh hh' hp hW
  have hr := row_facts l e hl he hle h
  have had : ip (e-l) (e+h • (e-l))=χ*h := by
    have hel : ip e l=1 := (real_inner_comm l e).trans hle
    simp only [inner_add_right,real_inner_smul_right,inner_sub_left,inner_sub_right,he,hle,hel,hl]; ring
  have hs : 0<√(1/p-χ*h^2) := sqrt_pos.2 hpos
  constructor
  · change ip (gain p • _) (gain p • _)+(noiseSD χ h p)*(noiseSD χ h p)=_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,hr.2,←pow_two,
      noise_sq hχ hχ₁ hh hh' hp hW]
    ring
  refine ⟨by change ip n n+0*0=1; rw [hnn]; norm_num,?_,?_,?_⟩
  · simp [R,N,path,ip2,inner_add_left,inner_sub_left,real_inner_smul_left,hen,hn]
  · simp [V,N,speed,ip2,inner_sub_left,real_inner_smul_left,hen,hn]
  · change ip (gain p • _) (gain p • _) + (-(gain p*χ*h)/√(1/p-χ*h^2))*(gain p*√(1/p-χ*h^2))=_
    rw [real_inner_smul_left,real_inner_smul_right,had]
    generalize hq : √(1/p-χ*h^2)=q at hs ⊢
    field_simp; ring
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem read_marks (l e : C) {χ h p : ℝ} (he : ip e e=1) (hle : ip l e=1) (z : E)
    (err : C→L[ℝ]E) (hzero : err l=0) :
    let sc := fun a:C=>ip e a • z+err a
    sc (path l e χ p h).1=gain p • (z+(1+h) • err e) ∧
      sc (speed l e χ p h).1=gain p • err e := by
  intro sc
  have hel : ip e l=1 := (real_inner_comm l e).trans hle
  simp only [sc,path,speed,inner_add_right,inner_sub_right,real_inner_smul_right,he,hel,
    map_smul,map_add,map_sub,hzero,sub_zero,sub_self,mul_zero,add_zero,mul_one,zero_smul,zero_add]
  constructor
  · module
  · trivial
end
end ColdStartV13.VisitTerminalReadGeometry
#print axioms ColdStartV13.VisitTerminalReadGeometry.orthonormal
#print axioms ColdStartV13.VisitTerminalReadGeometry.read_marks
