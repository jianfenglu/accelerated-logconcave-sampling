import ColdStartV13.VisitTerminalRankLift
import ColdStartV13.VisitTerminalFactorWindow
namespace ColdStartV13.VisitTerminalNoisyRow
open Real ColdStartV13.VisitTerminalRankLift
noncomputable section
variable {C E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "ip" => inner ℝ
def Lmap (l : C) (p χ : ℝ) : C →L[ℝ] C :=
  ContinuousLinearMap.id ℝ C + rk p χ • (innerSL ℝ l).smulRight l
theorem Lmap_apply (l x : C) (p χ : ℝ) : Lmap l p χ x=L l p χ x := by
  simp [Lmap,L,rank,smul_smul]
/-- A physical array is its linear read map. This formula defines the actual perturbed array. -/
def lift (B : C→L[ℝ]E) (l : C) (p χ : ℝ) (G : E) : C→L[ℝ]E :=
  B.comp (Lmap l p χ) + (√(1+p))⁻¹ • (innerSL ℝ l).smulRight G
theorem lift_apply (B : C→L[ℝ]E) (l x : C) (p χ : ℝ) (G : E) :
    lift B l p χ G x=B (L l p χ x)+(ip l x / √(1+p)) • G := by
  simp [lift,Lmap_apply,div_eq_inv_mul,smul_smul]
theorem lift_fixed (B : C→L[ℝ]E) (l n : C) (p χ : ℝ) (G : E) (hn : ip l n=0) :
    lift B l p χ G n=B n := by simp [lift_apply,L,rank,hn]
def row (l e : C) (h p χ : ℝ) := gain p • Linv l (p+2) χ (e+h • (e-l))
def noise (l e : C) (h p χ : ℝ) := ip l (row l e h p χ)/√(1+(p+2))
def fill (l e : C) (h p χ : ℝ) := √(1-‖row l e h p χ‖^2)
def obs (B : C→L[ℝ]E) (l e : C) (h p χ : ℝ) (G : E) :=
  gain p • (B (e+h • (e-l))+√(1/p-χ*h^2) • G)
theorem row_facts (l e : C) {χ : ℝ} (hl : ip l l=1+χ) (he : ip e e=1) (hle : ip l e=1) (h : ℝ) :
    ip l (e+h • (e-l))=1-χ*h ∧ ‖e+h • (e-l)‖^2=1+χ*h^2 := by
  have hel : ip e l=1 := (real_inner_comm l e).trans hle
  rw [←real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,hel,hl,he,hle]
  constructor <;> ring
theorem upper (l e : C) {χ p h : ℝ} (hl : ip l l=1+χ) (he : ip e e=1) (hle : ip l e=1)
    (hχ : 0≤χ) (hχ₁ : χ≤128/127) (hh : 0≤h) (hp : 10≤p) (hW : h*(p+2)≤3/2) :
    ‖row l e h p χ‖^2=p/(1+p)*(1+χ*h^2+(1-χ*h)^2/(p+2-χ)) ∧ ‖row l e h p χ‖≤1 := by
  have hβ : 0≤p/(1+p) := div_nonneg (by linarith) (by linarith)
  have hr : ‖row l e h p χ‖^2=p/(1+p)*(1+χ*h^2+(1-χ*h)^2/(p+2-χ)) := by
    rw [row,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,gain,Real.sq_sqrt hβ,
      norm_inv hχ (by linarith) _ _ hl,(row_facts l e hl he hle h).1,(row_facts l e hl he hle h).2]
  refine ⟨hr,?_⟩
  have hs := (VisitTerminalFactorWindow.filled_variance hχ hχ₁ hh hp hW).2
  rw [←hr] at hs
  nlinarith [sq_nonneg (‖row l e h p χ‖-1)]
theorem row_perp (l e n : C) (χ p h : ℝ) (hn : ip l n=0) (hen : ip e n=0) :
    ip (row l e h p χ) n=0 := by
  simp [row,Linv,rank,inner_add_left,inner_sub_left,real_inner_smul_left,hn,hen]
theorem through (B : C→L[ℝ]E) (l e : C) {χ p : ℝ} (h : ℝ) (hl : ip l l=1+χ)
    (hχ : 0≤χ) (hp : χ<p+2) (G H : E) :
    lift B l (p+2) χ G (row l e h p χ) + fill l e h p χ • H =
    gain p • B (e+h • (e-l)) + noise l e h p χ • G + fill l e h p χ • H := by
  rw [lift_apply]
  congr 2
  rw [←Lmap_apply,row,map_smul,Lmap_apply,inv_action hχ hp _ _ hl,map_smul]
end
end ColdStartV13.VisitTerminalNoisyRow
#print axioms ColdStartV13.VisitTerminalNoisyRow.upper
#print axioms ColdStartV13.VisitTerminalNoisyRow.through
