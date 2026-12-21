import ColdStartV13.VisitGaussianActualPostfitRoot
import ColdStartV13.VisitImpulseLocalClockOriginDefect

namespace ColdStartV13.VisitGaussianPostfitOutForce
open MeasureTheory ProbabilityTheory
open ColdStartV13.VisitShift ColdStartV13.GaussianSobolev ColdStartV13.VisitGrid ColdStartV13.ComparisonTableTree
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientCanonicalSkew
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockOriginDefect
open ColdStartV13.VisitGaussianInitialMismatch (rms)
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)

/-- The literal unscaled final comparison of Lemma fresh, on the original W.
The fitted zero-epoch force is unchanged on replacing the spare by zero. -/
def error (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x w:E):E:=
  out C r x (clockRow C hr hr1 x false 0 (w,0))-
    out C r x (flow C hr hr1 (x,w) (endpoint (C.q^2)))

theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ}(C:Data d),Amin≤C.A→∀(i:Root C.p)(l:Prefix C.p C.H)(x:V (Fin d)),
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn l.2)
      let D:=error C hr.1 hr.2 x
      let μ:=stdGaussian (V (Fin d))
      MemLp D 2 μ ∧ rms μ D≤(base C)⁻¹^target:=by
  obtain ⟨Amin,H⟩:=VisitImpulseLocalClockOriginDefect.actual (2*(target+1))
  refine ⟨Amin,?_⟩
  intro d C hA i l x hr D μ
  let f:=defect C hr.1 hr.2 x
  let ε:=(base C)⁻¹
  have hf:=H C hA i l x
  have hD:2≤base C:=(list_budget C i l).1
  have hε:0≤ε:=inv_nonneg.mpr ((by norm_num: (0:ℝ)≤2).trans hD)
  have hε2:ε≤1/2:=by
    rw [one_div]
    exact (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hD) (by norm_num)).2 hD
  have hF:rms μ f≤ε^(target+1):=by
    rw [VisitGaussianActualPostfitRoot.rms_square_root f hf.1]
    calc _≤Real.sqrt (ε^(2*(target+1))):=Real.sqrt_le_sqrt hf.2
         _=ε^(target+1):=by rw [mul_comm 2 (target+1),pow_mul,Real.sqrt_sq (pow_nonneg hε _)]
  have eq:D=(-2:ℝ) • f:=by
    funext w
    dsimp only [D,f,error,defect,Pi.smul_apply]
    rw [smul_smul]
    module
  rw [eq]
  refine ⟨hf.1.const_smul _,?_⟩
  change lpNorm ((-2:ℝ) • f) 2 μ≤ε^target
  rw [lpNorm_const_smul]
  change ‖(-2:ℝ)‖ * lpNorm f 2 μ≤ε^target
  rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  change 2*rms μ f≤ε^target
  calc _≤2*ε^(target+1):=mul_le_mul_of_nonneg_left hF (by norm_num)
       _=(2*ε)*ε^target:=by rw [pow_succ];ring
       _≤ε^target:=mul_le_of_le_one_left (pow_nonneg hε _)
         (by linarith only [hε2])
end
end ColdStartV13.VisitGaussianPostfitOutForce

#print axioms ColdStartV13.VisitGaussianPostfitOutForce.actual
