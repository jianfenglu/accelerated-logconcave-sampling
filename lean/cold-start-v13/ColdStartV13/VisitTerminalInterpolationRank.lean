import ColdStartV13.VisitTerminalInterpolationGeometry

/-! The true positive rank-one square-root lift and endpoint dictionary
of the terminal interpolation from the manuscript. -/
namespace ColdStartV13.VisitTerminalInterpolationRank
open Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitTerminalInterpolationGeometry ColdStartV13.VisitSparePhysical
open ColdStartV13.VisitInterpolatedMomentumLaw
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def liftScale (g : Geometry E) (p : ℝ) : ℝ := √(1-(chi g+1)/(1+p))
def rankLift (g : Geometry E) (p : ℝ) (x : E) : E :=
  x+((liftScale g p-1)*⟪ell g,x⟫/(chi g+1)) • ell g

theorem chi_add_one_pos (g : Geometry E) : 0 < chi g+1 := by
  linarith [(chi_eq_and_bounds g).2.1]

theorem rankLift_fixes (g : Geometry E) (p : ℝ) {x : E} (hx : ⟪ell g,x⟫=0) :
    rankLift g p x = x := by simp [rankLift,hx]

theorem ell_inner_lift (g : Geometry E) (p : ℝ) (x : E) :
    ⟪ell g,rankLift g p x⟫ = liftScale g p*⟪ell g,x⟫ := by
  have hLL : ⟪ell g,ell g⟫ = chi g+1 := by
    rw [ell_ell,(chi_eq_and_bounds g).1,inv_pow]
  rw [rankLift,inner_add_right,real_inner_smul_right,hLL]
  field_simp [(chi_add_one_pos g).ne']
  ring

theorem liftScale_square (g : Geometry E) {p : ℝ} (hp : 10 ≤ p) :
    liftScale g p^2 = 1-(chi g+1)/(1+p) := by
  have hD : 0 < 1+p := by linarith
  exact sq_sqrt (sub_nonneg.mpr ((div_le_one hD).mpr (by linarith [(chi_eq_and_bounds g).2.2])))

theorem rankLift_square (g : Geometry E) {p : ℝ} (hp : 10 ≤ p) (x : E) :
    rankLift g p (rankLift g p x) = x-(⟪ell g,x⟫/(1+p)) • ell g := by
  have hD : 1+p ≠ 0 := by linarith
  have hχ := (chi_add_one_pos g).ne'
  conv_lhs => rw [rankLift,ell_inner_lift,rankLift]
  rw [add_assoc,←add_smul]
  have hco :
      (liftScale g p-1)*⟪ell g,x⟫/(chi g+1) +
        (liftScale g p-1)*(liftScale g p*⟪ell g,x⟫)/(chi g+1) =
        -(⟪ell g,x⟫/(1+p)) := by
    calc
      _ = ((liftScale g p)^2-1)*⟪ell g,x⟫/(chi g+1) := by ring
      _ = _ := by
        rw [liftScale_square g hp]
        field_simp [hD,hχ]; ring
  rw [hco,neg_smul,←sub_eq_add_neg]

theorem lift_positive (g : Geometry E) (p : ℝ) (x : E) :
    0 ≤ ⟪x,rankLift g p x⟫ := by
  let k := ⟪ell g,x⟫/(chi g+1)
  have hk : k*(chi g+1) = ⟪ell g,x⟫ :=
    div_mul_cancel₀ _ (chi_add_one_pos g).ne'
  have hLL : ⟪ell g,ell g⟫ = chi g+1 := by
    rw [ell_ell,(chi_eq_and_bounds g).1,inv_pow]
  have hx : ⟪x,ell g⟫ = ⟪ell g,x⟫ := real_inner_comm _ _
  have hE' : ⟪x,rankLift g p x⟫ =
      ⟪x-k • ell g,x-k • ell g⟫+liftScale g p*k^2*(chi g+1) := by
    have hC : (liftScale g p-1)*⟪ell g,x⟫/(chi g+1) = (liftScale g p-1)*k := by
      dsimp [k]
      ring
    rw [rankLift,hC]
    simp only [inner_add_right,inner_sub_right,inner_sub_left,
      real_inner_smul_left,real_inner_smul_right,hx,hLL,←hk]
    ring
  rw [hE']
  exact add_nonneg real_inner_self_nonneg
    (mul_nonneg (mul_nonneg (sqrt_nonneg _) (sq_nonneg _)) (chi_add_one_pos g).le)

def readAfterLift {I : Type*} [Fintype I] (g : Geometry E)
    (B : E →L[ℝ] EuclideanSpace ℝ I) (p : ℝ) (G : EuclideanSpace ℝ I) (x : E) :
    EuclideanSpace ℝ I := B (rankLift g p x)+(⟪ell g,x⟫/√(1+p)) • G

theorem readAfterLift_keeps_orthogonal {I : Type*} [Fintype I] (g : Geometry E)
    (B : E →L[ℝ] EuclideanSpace ℝ I) (p : ℝ) (G : EuclideanSpace ℝ I) {x : E}
    (hx : ⟪ell g,x⟫=0) :
    readAfterLift g B p G x = B x := by
  simp [readAfterLift,rankLift_fixes g p hx,hx]

theorem terminal_rank_noise {p : ℝ} (hp : 10 ≤ p) (g : Geometry E) :
    (precisionGain p)⁻¹*(liftScale g p/√(1+p)) =
      precisionGain p*√(1/p-chi g*(1/p)^2) := by
  let b := precisionGain p
  let k := chi g
  have hp₀ : 0 < p := by linarith
  have hD : 0 < 1+p := by linarith
  have hk : 0 ≤ k := (chi_eq_and_bounds g).2.1
  have hkp : k ≤ p := by linarith [(chi_eq_and_bounds g).2.2]
  have hb : 0 < b := by unfold b precisionGain; positivity
  have hb2 : b^2 = p/(1+p) := sq_sqrt (by positivity)
  have hn : 0 ≤ 1/p-k*(1/p)^2 := by
    rw [show 1/p-k*(1/p)^2 = (p-k)/p^2 by field_simp]
    exact div_nonneg (by linarith) (sq_nonneg _)
  change b⁻¹*(liftScale g p/√(1+p)) = b*√(1/p-k*(1/p)^2)
  refine (pow_left_inj₀ (mul_nonneg (inv_nonneg.mpr hb.le)
    (div_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (mul_nonneg hb.le (sqrt_nonneg _))
    (by decide : 2 ≠ 0)).mp ?_
  rw [mul_pow,mul_pow,div_pow,inv_pow,hb2]
  change (p/(1+p))⁻¹*(liftScale g p^2/(√(1+p))^2) =
    p/(1+p)*(√(1/p-k*(1/p)^2))^2
  rw [liftScale_square g hp,sq_sqrt hD.le,sq_sqrt hn]
  change (p/(1+p))⁻¹*((1-(k+1)/(1+p))/(1+p)) =
    p/(1+p)*(1/p-k*(1/p)^2)
  field_simp
  ring

theorem terminalRead_inverse_precision {I : Type*} [Fintype I] (g : Geometry E)
    (B : E →L[ℝ] EuclideanSpace ℝ I) {p : ℝ} (hp : 10 ≤ p) (G : EuclideanSpace ℝ I) :
    terminalRead g B p (1/p) G =
      (precisionGain p)⁻¹ • readAfterLift g B p G (rankLift g p g.e) := by
  have hP : 0 < p := by linarith
  have hD : 0 < 1+p := by linarith
  let b := precisionGain p
  have hb : 0 < b := by unfold b precisionGain; positivity
  have hb2 : b^2 = p/(1+p) := sq_sqrt (by positivity)
  have hE : ⟪ell g,g.e⟫ = 1 := (real_inner_comm _ _).trans (e_ell g)
  have hC : b⁻¹ • (g.e-(1/(1+p)) • ell g) = b • (g.e+(1/p) • d0 g) := by
    have hcoeff : b/(p) = b⁻¹/(1+p) := by
      field_simp [hb.ne']
      nlinarith [show b^2*(1+p) = p from (eq_div_iff hD.ne').mp hb2]
    have hcoeff' : b+b/p = b⁻¹ := by
      have ht : b^2*(1+p)=p := (eq_div_iff hD.ne').mp hb2
      field_simp [hb.ne']
      nlinarith
    have hp_mul : b*(1/p) = b/p := by ring
    have hD_mul : b⁻¹*(1/(1+p)) = b⁻¹/(1+p) := by ring
    calc
      _ = b⁻¹ • g.e - (b⁻¹/(1+p)) • ell g := by rw [smul_sub,smul_smul,hD_mul]
      _ = (b+b/p) • g.e - (b/p) • ell g := by rw [hcoeff',hcoeff]
      _ = _ := by simp only [d0,smul_sub,smul_add,smul_smul,hp_mul,add_smul,add_sub_assoc]
  change b • (B (g.e+(1/p) • d0 g)+ √(1/p-chi g*(1/p)^2) • G) =
    b⁻¹ • (B (rankLift g p (rankLift g p g.e))+
      (⟪ell g,rankLift g p g.e⟫/√(1+p)) • G)
  rw [rankLift_square g hp,ell_inner_lift,hE,mul_one,smul_add,smul_add,smul_smul,smul_smul,
    ←B.map_smul,←B.map_smul,hC,terminal_rank_noise hp g]

end
end ColdStartV13.VisitTerminalInterpolationRank
open ColdStartV13.VisitTerminalInterpolationRank
#print axioms rankLift_square
#print axioms readAfterLift_keeps_orthogonal
#print axioms terminalRead_inverse_precision
