import ColdStartV13.V0107NativeCost

/-! Reduction of the native resource-bounded program to its literal addressed
moderate driver, and the exact agreement of the split input and output scales
with the single factor in the manuscript. No assumption about a sample law. -/
namespace ColdStartV13.V0107Literal
open Real
open ColdStartV13.V0107Native ColdStartV13.VisitController ColdStartV13.VisitArithmetic
open ColdStartV13.Precision ColdStartV13.VisitScheduledDriver ColdStartV13.VisitGaussianSupply
open ColdStartV13.VisitModerateRunBudget ColdStartV13.VisitOuterArithmetic ColdStartV13.VisitVectorArithmetic
open ColdStartV13.V13OriginalDispatch ColdStartV13.ConditionDispatch ColdStartV13.ConditionSplitAbsorption
noncomputable section
set_option maxHeartbeats 500000

theorem literal_moderate {d : ℕ} (A : ℕ) (ε m L : ℝ) (xstar : Vec d) (raw : Vec d → Vec d)
    (w : RawInput d ε m L) (h : L/m ≤ size d ε^thresholdPower) :
    let t := program raw xstar A ε m L w
    let s := scheduledRun A ε (L/m) 1 0
      (fun y => (normalizedOracleRun xstar (√L)⁻¹ raw y).value) (source w.1)
    t.value.sample = xstar+(√L)⁻¹ • s.value.1 ∧ t.value.queries = s.value.2.gradientCount := by
  intro t s
  constructor <;> simp only [t,s,program,originalRun,Exec.thenDo,opDiv,opSqrt,run,dispatchRun_exact,
    decide_eq_false (not_lt_of_ge h),Bool.false_eq_true,ite_false,Exec.pure,addNoiseRun_exact,one_div]

/-- Nothing beyond the user's full gradient is evaluated by the two adapters. -/
theorem literal_force_scale {d : ℕ} (a L : ℝ) (ha : 0 ≤ a) (xstar : Vec d) (raw : Vec d → Vec d) :
    (fun x => (normalizedOracleRun 0 (√(a/1))
      (fun y => (normalizedOracleRun xstar (√L)⁻¹ raw y).value) x).value) =
      (fun x => (normalizedOracleRun xstar (√(a/L)) raw x).value) := by
  have hs : √(a/L) = (√L)⁻¹ * √a := by rw [Real.sqrt_div ha,div_eq_mul_inv,mul_comm]
  funext x
  simp only [div_one,normalizedOracleRun_exact,zero_add,smul_smul,hs,mul_comm]

theorem literal_stopped_readout {d : ℕ} (xstar leaf smooth : Vec d) (a L e : ℝ) (ha : 0 ≤ a) :
    xstar + (√L)⁻¹ • (decodeScaleRun 0 leaf smooth a 1 e).value =
      xstar + √(a/L) • (leaf + e • smooth) := by
  rw [decodeScaleRun_exact,div_one,zero_add,smul_smul,Real.sqrt_div ha,div_eq_mul_inv,mul_comm (√a)]

end
end ColdStartV13.V0107Literal

#assert_standard_axioms ColdStartV13.V0107Literal.literal_moderate
#assert_standard_axioms ColdStartV13.V0107Literal.literal_force_scale
#assert_standard_axioms ColdStartV13.V0107Literal.literal_stopped_readout
#assert_standard_axioms ColdStartV13.VisitController.decoder_terminal
#assert_standard_axioms ColdStartV13.VisitDecoderArithmeticCore.decoderCoreRun_has_stop
