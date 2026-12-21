import ColdStartV13.V0903ClockRemainderAxes
import ColdStartV13.V0903ClockRemainderSpare

/-! Dimension-free pointwise price for the exact physical-time three-row
remainder on the same genuine lower observation and upper spare law. -/
namespace ColdStartV13.V0903ClockRemainderPrice
open MeasureTheory ProbabilityTheory Real Set
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (C act ncol init ax dirs)
open ColdStartV13.VisitTerminalComplementLift (vec)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open ColdStartV13.VisitCoefficientPhysicalPath (mass)
open ColdStartV13.V0903ClockRemainderSpare (low high yrow nrow orow)
noncomputable section
variable {A S:Type*}[MeasurableSpace A][MeasurableSpace S]{d m:ℕ}
local notation "X" => Space d
local notation "W" => vec (Option (Fin (m+1))×Fin d)
local notation "γ" => stdGaussian X

theorem actual (μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (D:A→Fin m→X)(mD:Measurable D)(Z:A→X)(mZ:Measurable Z)
    (a:Fin m→ℝ)(i:Fin m){s:ℝ}(hs:s∈Icc (0:ℝ) (1/16))(ha:mass a≤2)
    (R E:A→W)(mR:Measurable R)(mE:Measurable E)(iR:MemLp R 2 μ)(iE:MemLp E 2 μ)
    {p:ℝ}(hp:10≤p):
    let η:=fun t:ℝ=>fun j=>t*a j
    let e:=fun t=>act (η t)
    let n:=fun t=>ncol (η t) i
    let O:=low Y D Z (η s) i p
    let B:=high Y D Z (η s) (p+2)
    let G:=fun f:A→X=>cost ((μ.prod γ).prod γ) O (fun z=>f z.1.1)
    let U:=fun f:A→W=>cost (μ.prod γ) B (fun z=>f z.1)
    G (yrow (η s) i R E)+G (nrow (η s) i (deriv n s) R E)+
      G (orow (η s) (deriv e s) p R E)≤60*(U R+U E):=by
  intro η e n O B G U
  obtain ⟨_,_,he,hn,hm⟩:=V0903ClockRemainderAxes.jet a i hs ha
  have hd:=dirs (η s) i hm
  have eu:‖act (η s)‖=1:=by
    have h:=hd.1
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (act (η s))]
  have nu:‖ncol (η s) i‖=1:=by
    have h:=hd.2.2.2.2.2.1
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith only [h,norm_nonneg (ncol (η s) i)]
  have fu:‖init i‖=1:=by simp [init,ax,EuclideanSpace.single]
  have gu:|gain p|≤1:=by
    change |√(p/(1+p))|≤1
    rw [abs_of_nonneg (sqrt_nonneg _)]
    exact (Real.sqrt_le_one).2 ((div_le_one (by linarith)).2 (by linarith))
  have h:=V0903ClockRemainderSpare.actual μ Y mY D mD Z mZ (η s) i hm R E mR mE iR iE
    (deriv n s) (deriv e s) hp
  dsimp only at h
  simp only [eu,nu,fu,mul_one] at h
  change ‖deriv e s‖≤2 at he
  change ‖deriv n s‖≤5 at hn
  have g2:=pow_le_pow_left₀ (abs_nonneg _) gu 2
  have e2:=pow_le_pow_left₀ (mul_nonneg (abs_nonneg (gain p)) (norm_nonneg _))
    (mul_le_mul gu he (norm_nonneg _) (by norm_num)) 2
  have n2:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  have r:0≤U R:=integral_nonneg (fun _=>sq_nonneg _)
  have t:0≤U E:=integral_nonneg (fun _=>sq_nonneg _)
  have c₁:2*(((1/2:ℝ))^2+1^2+|gain p|^2)≤60:=by linarith only [g2]
  have c₂:2*(((1/2:ℝ))^2+‖deriv n s‖^2+(|gain p| *‖deriv e s‖)^2)≤60:=by linarith only [e2,n2]
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_right c₁ r)
    (mul_le_mul_of_nonneg_right c₂ t)).trans_eq (mul_add (60:ℝ) (U R) (U E)).symm)

end
end ColdStartV13.V0903ClockRemainderPrice
#assert_standard_axioms ColdStartV13.V0903ClockRemainderPrice.actual
