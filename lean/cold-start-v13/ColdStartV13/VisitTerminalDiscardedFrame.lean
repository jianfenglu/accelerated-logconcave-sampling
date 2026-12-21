import ColdStartV13.VisitTerminalPhysicalFrame
import ColdStartV13.VisitTerminalDoubleLossEnergy
import ColdStartV13.VisitStackTestedHilbertPrice

namespace ColdStartV13.VisitTerminalDiscardedFrame
open Real ContinuousLinearMap
open ColdStartV13.VisitTerminalRankLift ColdStartV13.VisitGramGeometry
open ColdStartV13.VisitStackTestedHilbertPrice
open scoped RealInnerProductSpace
noncomputable section
variable {C E : Type*} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [CompleteSpace C]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "ip" => inner ℝ

omit [CompleteSpace C] in
/-- In the actual noisy lift the two retained axes are the original
impulse N and the normalized L_p e row, not e at finite p. -/
theorem actual_axes (l e n : C) {p χ : ℝ} (hχ : 0≤χ) (hp : χ<p)
    (hl : ip l l=1+χ) (he : ip e e=1) (hn : ip n n=1)
    (hle : ip l e=1) (hln : ip l n=0) (hen : ip e n=0) :
    let b := gain p
    let v := b⁻¹ • L l p χ e
    ip n n=1 ∧ ip v v=1 ∧ ip v n=0 := by
  intro b v
  have hp₀ : 0<p := hχ.trans_lt hp
  have hb : 0<b := Real.sqrt_pos.mpr (div_pos hp₀ (by linarith))
  have hb₂ : b^2=p/(1+p) := Real.sq_sqrt (div_nonneg hp₀.le (by linarith))
  have hE : ‖e‖^2=1 := (real_inner_self_eq_norm_sq e).symm.trans he
  have hL : ‖L l p χ e‖^2=b^2 := by
    rw [norm_lift hχ hp l e hl,hE,hle,hb₂]
    field_simp
    ring
  have hFix : L l p χ n=n := by simp [L,rank,hln]
  have hOrth : ip (L l p χ e) n=0 := by
    rw [L,selfadj,←L,hFix,hen]
  refine ⟨hn,?_,?_⟩
  · change ip (b⁻¹ • L l p χ e) (b⁻¹ • L l p χ e)=1
    rw [real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hb.le),mul_pow,hL]
    field_simp [hb.ne']
  · change ip (b⁻¹ • L l p χ e) n=0
    rw [real_inner_smul_left,hOrth,mul_zero]

/-- Subtracting the two exact retained axes is an orthogonal
contraction. Its use on the full Gaussian mark does not multiply
the score price by the number of discarded spatial directions. -/
def discard (a b : C) : C→L[ℝ]C :=
  ContinuousLinearMap.id ℝ C-(innerSL ℝ a).smulRight a-(innerSL ℝ b).smulRight b

omit [CompleteSpace C] in
theorem discard_facts (a b : C) (ha : ip a a=1) (hb : ip b b=1) (hab : ip a b=0) :
    (∀ u,ip a (discard a b u)=0 ∧ ip b (discard a b u)=0) ∧ ‖discard a b‖≤1 := by
  have hba : ip b a=0 := (real_inner_comm a b).trans hab
  have hd (u : C) : discard a b u=u-ip a u • a-ip b u • b := rfl
  have hz (u : C) : ip a (discard a b u)=0 ∧ ip b (discard a b u)=0 := by
    rw [hd]
    have hsa : ‖a‖^2=1 := (real_inner_self_eq_norm_sq a).symm.trans ha
    have hsb : ‖b‖^2=1 := (real_inner_self_eq_norm_sq b).symm.trans hb
    simp [inner_sub_right,real_inner_smul_right,hsa,hsb,hab,hba]
  refine ⟨hz,opNorm_le_bound _ zero_le_one ?_⟩
  intro u
  rw [one_mul]
  have he : u=discard a b u+ip a u • a+ip b u • b := by rw [hd]; abel
  have hA : ip (discard a b u) a=0 := (real_inner_comm _ _).trans (hz u).1
  have hB : ip (discard a b u) b=0 := (real_inner_comm _ _).trans (hz u).2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have he' := congrArg (fun v : C=>‖v‖^2) he
  rw [norm_add_sq_real,norm_add_sq_real] at he'
  simp only [inner_add_left,real_inner_smul_left,real_inner_smul_right,hA,hB,hab,mul_zero,add_zero] at he'
  linarith only [he',sq_nonneg ‖ip a u • a‖,sq_nonneg ‖ip b u • b‖]

/-- The leading one-row mark is exactly annihilated by the
discarded-frame selector, so the Gaussian conditional Fisher price
of the discarded reference involves only the actual error array. -/
theorem discarded_score [FiniteDimensional ℝ C] [FiniteDimensional ℝ E] {I : Type} [Fintype I] (e : OrthonormalBasis I ℝ C)
    (a b : C) (ha : ip a a=1) (hb : ip b b=1) (hab : ip a b=0) (z : E) (U : C→L[ℝ]E) :
    let Q := discard a b
    let R := (innerSL ℝ b).smulRight z+U
    R.comp Q=U.comp Q ∧ hsSq e (R.comp Q)≤hsSq e U := by
  intro Q R
  obtain ⟨hQ,hNorm⟩ := discard_facts a b ha hb hab
  have hEq : R.comp Q=U.comp Q := by
    ext u
    change ip b (Q u) • z+U (Q u)=U (Q u)
    rw [(hQ u).2,zero_smul,zero_add]
  refine ⟨hEq,?_⟩
  rw [hEq]
  exact (hs_comp_right e e U Q).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun i _=>sq_nonneg _) (by
      simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hNorm 2))

#print axioms actual_axes
#print axioms discard_facts
#print axioms discarded_score
end
end ColdStartV13.VisitTerminalDiscardedFrame
