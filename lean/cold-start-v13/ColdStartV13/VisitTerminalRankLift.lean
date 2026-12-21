import ColdStartV13.VisitSparePhysical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
namespace ColdStartV13.VisitTerminalRankLift
open Real
noncomputable section
variable {C : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
local notation "ip" => inner ℝ
def rank (l : C) (k : ℝ) (x : C) : C := x+(k*ip l x) • l
theorem selfadj (l x y : C) (k : ℝ) : ip (rank l k x) y=ip x (rank l k y) := by
  simp only [rank,inner_add_left,real_inner_smul_left,inner_add_right,real_inner_smul_right]
  rw [real_inner_comm x l]
  ring
theorem comp (l x : C) (a b : ℝ) :
    rank l a (rank l b x)=rank l (a+b+a*b*ip l l) x := by
  simp only [rank,inner_add_right,real_inner_smul_right,add_assoc,←add_smul]
  congr 2
  ring
theorem square (l x : C) (k : ℝ) :
    ‖rank l k x‖^2=‖x‖^2+(2*k+k^2*ip l l)*(ip l x)^2 := by
  rw [←real_inner_self_eq_norm_sq,selfadj,comp]
  simp only [rank,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm x l]
  ring
theorem left_coord (l x : C) (k : ℝ) : ip l (rank l k x)=(1+k*ip l l)*ip l x := by
  simp only [rank,inner_add_right,real_inner_smul_right]
  ring
def eig (p χ : ℝ) := √((p-χ)/(1+p))
def gain (p : ℝ) := √(p/(1+p))
def rk (p χ : ℝ) := (eig p χ-1)/(1+χ)
def ik (p χ : ℝ) := ((eig p χ)⁻¹-1)/(1+χ)
def L (l : C) (p χ : ℝ) := rank l (rk p χ)
def Linv (l : C) (p χ : ℝ) := rank l (ik p χ)
theorem eig_pos {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) : 0<eig p χ := by
  unfold eig; exact Real.sqrt_pos.2 (div_pos (by linarith) (by linarith))
theorem eig_sq {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) : (eig p χ)^2=(p-χ)/(1+p) := by
  unfold eig; exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
theorem coeffs {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) :
    2*rk p χ+(rk p χ)^2*(1+χ)= -(1+p)⁻¹ ∧
    2*ik p χ+(ik p χ)^2*(1+χ)= (p-χ)⁻¹ ∧
    rk p χ+ik p χ+rk p χ*ik p χ*(1+χ)=0 := by
  have he := eig_pos hχ hp
  have hs := eig_sq hχ hp
  have h1 : 0<1+χ := by linarith
  have h2 : 0<1+p := by linarith
  have h3 : 0<p-χ := by linarith
  have heq : (eig p χ)^2*(1+p)=p-χ := (eq_div_iff h2.ne').mp hs
  unfold rk ik
  constructor
  · field_simp
    linear_combination heq
  constructor
  · field_simp
    linear_combination -heq
  · field_simp
    ring
theorem sqrt_action {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) (l x : C) (hl : ip l l=1+χ) :
    L l p χ (L l p χ x)=x-((1+p)⁻¹*ip l x) • l := by
  simp only [L]
  rw [comp,hl,show rk p χ+rk p χ+rk p χ*rk p χ*(1+χ)= -(1+p)⁻¹ by
    convert (coeffs hχ hp).1 using 1; ring ]
  simp [rank,sub_eq_add_neg]
theorem inv_action {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) (l x : C) (hl : ip l l=1+χ) :
    L l p χ (Linv l p χ x)=x := by
  rw [L,Linv,comp,hl,(coeffs hχ hp).2.2]; simp [rank]
theorem norm_lift {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) (l x : C) (hl : ip l l=1+χ) :
    ‖L l p χ x‖^2=‖x‖^2-(ip l x)^2/(1+p) := by
  rw [L,square,hl,(coeffs hχ hp).1]; ring
theorem norm_inv {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p) (l x : C) (hl : ip l l=1+χ) :
    ‖Linv l p χ x‖^2=‖x‖^2+(ip l x)^2/(p-χ) := by
  rw [Linv,square,hl,(coeffs hχ hp).2.1]; ring
end
end ColdStartV13.VisitTerminalRankLift
#print axioms ColdStartV13.VisitTerminalRankLift.sqrt_action
#print axioms ColdStartV13.VisitTerminalRankLift.norm_inv
