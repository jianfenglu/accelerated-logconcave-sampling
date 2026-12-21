import ColdStartV13.VisitTerminalWeightedRows
import ColdStartV13.StandardAxiomAudit

/-! On a single probability space a signed physical drift row can be
priced *after projecting both of its source marks*. This allows the
three-row comparison to charge the finite-precision fields rather
than the unattenuated raw amplitudes. -/
namespace ColdStartV13.V0903ClockRemainderCost
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open ColdStartV13.OUProjection (memLp_condExp)
noncomputable section
variable {A B E F:Type*}[MeasurableSpace A][mB:MeasurableSpace B]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][CompleteSpace E]
  [NormedAddCommGroup F][InnerProductSpace ℝ F][CompleteSpace F]

theorem row (μ:Measure A)[IsFiniteMeasure μ](T:A→B)(mT:Measurable T)
    (f:A→E)(hf:MemLp f 2 μ)(P:E→L[ℝ]F):
    cost μ T (P ∘ f)≤‖P‖^2*cost μ T f:=by
  let m:=mB.comap T
  have e:=P.comp_condExp_comm (m:=m) (hf.integrable (by norm_num))
  have i:=memLp_condExp mT.comap_le hf
  have iP:=P.comp_memLp' i
  unfold cost
  rw [integral_congr_ae (e.symm.mono (fun _ h=>congrArg (fun x:F=>‖x‖^2) h)),
    ←integral_const_mul]
  refine integral_mono (iP.integrable_norm_pow' (p:=2))
    ((i.integrable_norm_pow' (p:=2)).const_mul _) (fun z=>?_ )
  exact (pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm _) 2).trans_eq (mul_pow _ _ _)

theorem two (μ:Measure A)[IsFiniteMeasure μ](T:A→B)(mT:Measurable T)
    (f g:A→E)(hf:MemLp f 2 μ)(hg:MemLp g 2 μ)(P Q:E→L[ℝ]F):
    cost μ T (fun z=>P (f z)+Q (g z))≤2*(‖P‖^2*cost μ T f+‖Q‖^2*cost μ T g):=by
  have e:=VisitTerminalWeightedRows.native_split μ T mT (P ∘ f) (Q ∘ g)
    (P.comp_memLp' hf) (Q.comp_memLp' hg) 1
  simp only [one_smul,one_pow,mul_one] at e
  have p:=row μ T mT f hf P
  have q:=row μ T mT g hg Q
  exact e.trans ((add_le_add (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤2))).trans_eq (by ring))

end
end ColdStartV13.V0903ClockRemainderCost
#assert_standard_axioms ColdStartV13.V0903ClockRemainderCost.two
