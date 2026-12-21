import ColdStartV13.VisitTerminalProjectionForce

namespace ColdStartV13.VisitTerminalShiftedPhysicalForce
open MeasureTheory ProbabilityTheory InformationTheory Set
open ColdStartV13.GibbsCurvature ColdStartV13.GibbsFourthMoment
open ColdStartV13.VisitTerminalProjectionForce ColdStartV13.VisitTerminalShearReferenceLaw
open ColdStartV13.VisitTerminalTwoProjectionGeometry
open scoped NNReal ENNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem force_shear_lip (F : E→E) {a : NNReal} (hF : LipschitzWith a F) (x : E) (c : ℝ) :
    LipschitzWith (a*‖c‖₊) (fun n=>F (x-c • n)) := by
  apply LipschitzWith.of_dist_le_mul
  intro n m
  have h := hF.dist_le_mul (x-c • n) (x-c • m)
  rw [dist_eq_norm,dist_eq_norm,show (x-c • n)-(x-c • m)=(-c) • (n-m) by module,
    norm_smul,norm_neg] at h
  simpa only [NNReal.coe_mul,coe_nnnorm,dist_eq_norm,mul_assoc] using h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem force_memLp (G : E→E) {B : NNReal} (hG : LipschitzWith B G)
    (p : Measure E) [IsProbabilityMeasure p] (hP : MemLp (id:E→E) 2 p) :
    MemLp G 2 p := by
  let f := G-fun _=>G 0
  have hf : LipschitzWith B f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (G x-G 0) (G y-G 0)≤_
    rw [dist_eq_norm, sub_sub_sub_cancel_right,←dist_eq_norm]
    exact hG.dist_le_mul x y
  have hfp : MemLp f 2 p := hf.comp_memLp (by simp [f]) hP
  have h := hfp.add (memLp_const (G 0))
  have hEq : G=f+fun _=>G 0 := funext (fun x=>by change G x=G x-G 0+G 0;abel)
  rw [hEq]
  exact h

/-- The two actual conditional force means are tested against the
discarded-position reference with its correct original shear. The
factor is a²c², with no density-ratio or conditional moment assumption
on the force itself. -/
theorem conditional_physical_force [Nontrivial E]
    (p : Measure E) [IsProbabilityMeasure p] (W : E→ℝ) (hW : Continuous W)
    (hC : ConvexOn ℝ univ W) (F : E→E) {a : NNReal} (ha : 0<a)
    (hF : LipschitzWith a F) {c : ℝ} (hc : 0<c)
    (x n₀ : E) (hMode : ∀ n,potential W c x n₀≤potential W c x n)
    (hP : MemLp (id:E→E) 2 p) :
    let G := fun n=>F (x-c • n)
    ENNReal.ofReal (‖(∫ n,G n ∂p)-(∫ n,G n ∂gibbs (potential W c x))‖^2) ≤
      ENNReal.ofReal (2*((a:ℝ)*c)^2)*klDiv p (gibbs (potential W c x)) := by
  intro G
  let R := potential W c x
  have hR : Continuous R := by
    change Continuous (fun n=>W (x-c • n)+(1/2)*‖n‖^2)
    fun_prop
  have hRC : StrongConvexOn univ (1:ℝ) R := discarded_reference_curvature hC c x
  let _ : IsProbabilityMeasure (gibbs R) :=
    gibbs_probability (gibbs_integrable_of_mode zero_lt_one hRC hR n₀ hMode)
  have hM2 : MemLp (id : E→E) 2 (gibbs R) :=
    (gibbs_fourth_moment_of_mode zero_lt_one hR hRC n₀ hMode).mono_exponent (by norm_num)
  have hG : LipschitzWith (a*‖c‖₊) G := force_shear_lip F hF x c
  have hA : 0<(a:ℝ)*c := mul_pos ha hc
  apply shear_force_price p W hW c x n₀ hC hMode hP G hA _ (force_memLp G hG p hP)
    (force_memLp G hG (gibbs R) hM2)
  intro n m
  simpa only [NNReal.coe_mul,coe_nnnorm,Real.norm_of_nonneg hc.le] using hG.norm_sub_le n m

#print axioms conditional_physical_force
end
end ColdStartV13.VisitTerminalShiftedPhysicalForce
