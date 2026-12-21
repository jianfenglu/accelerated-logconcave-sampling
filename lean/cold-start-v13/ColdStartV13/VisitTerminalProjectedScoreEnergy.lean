import ColdStartV13.VisitTerminalShiftedPhysicalForce
import ColdStartV13.VisitTerminalConditionalScoreDirection

namespace ColdStartV13.VisitTerminalProjectedScoreEnergy
open MeasureTheory ProbabilityTheory InformationTheory Real Set
open ColdStartV13.VisitTerminalShearReferenceLaw ColdStartV13.VisitTerminalShiftedPhysicalForce
open ColdStartV13.GibbsCurvature
open scoped ENNReal NNReal
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Position score after the literal second projection. Here uₓ uses
the same conditional old position and the same conditional force
difference identified by relative_directional. No separate smallness
of the two force means is assumed. -/
theorem position_energy (p : Measure E) [IsProbabilityMeasure p]
    (W : E→ℝ) (hW : Continuous W) (hcW : ConvexOn ℝ univ W)
    (F : E→E) {a : NNReal} (ha : 0<a) (hF : LipschitzWith a F)
    {c : ℝ} (hc : 0<c) (x n₀ : E) (hM : ∀ n,potential W c x n₀≤potential W c x n)
    (hP : MemLp (id:E→E) 2 p)
    (u v : E)
    (hu : u=v+((∫ n,F (x-c • n) ∂p)-(∫ n,F (x-c • n) ∂gibbs (potential W c x)))) :
    ENNReal.ofReal (‖u‖^2) ≤ ENNReal.ofReal (2*‖v‖^2)+
      ENNReal.ofReal (4*((a:ℝ)*c)^2)*klDiv p (gibbs (potential W c x)) := by
  let w := (∫ n,F (x-c • n) ∂p)-(∫ n,F (x-c • n) ∂gibbs (potential W c x))
  let D := klDiv p (gibbs (potential W c x))
  let K := ((a:ℝ)*c)^2
  have hK : 0≤K := sq_nonneg _
  have hw : ENNReal.ofReal (‖w‖^2)≤ENNReal.ofReal (2*K)*D :=
    conditional_physical_force p W hW hcW F ha hF hc x n₀ hM hP
  have hU : ‖u‖^2≤2*‖v‖^2+2*‖w‖^2 := by
    change u=v+w at hu
    rw [hu]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans ?_
    nlinarith [sq_nonneg (‖v‖-‖w‖)]
  change ENNReal.ofReal (‖u‖^2) ≤ ENNReal.ofReal (2*‖v‖^2)+ENNReal.ofReal (4*K)*D
  refine (ENNReal.ofReal_le_ofReal hU).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  apply add_le_add le_rfl
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
  refine (show ENNReal.ofReal 2*ENNReal.ofReal (‖w‖^2) ≤ ENNReal.ofReal 2*(ENNReal.ofReal (2*K)*D) by gcongr).trans_eq ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),show 2*(2*K)=4*K by ring]

#print axioms position_energy
end
end ColdStartV13.VisitTerminalProjectedScoreEnergy
