import ColdStartV13.V0903ClockRemainderCost
import ColdStartV13.VisitTerminalNativeRows
import ColdStartV13.VisitTerminalComplementLift
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Exact three-dimensional drift remainder cost on the physical padded
frame.  The lower observation has the original root and momentum; its
upper bound only uses the *observed* spare at p+2.  No unattenuated
upper-energy substitution or per-position uniform bound is made. -/
namespace ColdStartV13.V0903ClockRemainderSpare
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space)
open ColdStartV13.VisitTerminalPaddedFrame (C act ncol init rho sp gs ldir dirs)
open ColdStartV13.VisitTerminalComplementLift (vec lift lift_inner)
open ColdStartV13.VisitTerminalFreeAxes (inflate)
open ColdStartV13.VisitTerminalNativeRows (rows)
open ColdStartV13.VisitTerminalRankLift (gain)
open ColdStartV13.VisitTerminalNoisyRow (obs)
open ColdStartV13.VisitTerminalProjectedLaw (cost)
open ColdStartV13.VisitSparePhysical (spareGain)
open ColdStartV13.VisitSubarrayCoordinates (spareCompletion)
noncomputable section
variable {A S:Type*}[MeasurableSpace A][MeasurableSpace S]{d m:ℕ}
local notation "X" => Space d
local notation "W" => vec (Option (Fin (m+1))×Fin d)
local notation "γ" => (stdGaussian X)

def read (r:C m):W→L[ℝ]X:=(lift r).adjoint

theorem read_norm (r:C m):‖read (d:=d) r‖≤‖r‖:=by
  unfold read
  rw [adjoint.norm_map]
  apply opNorm_le_bound _ (norm_nonneg _)
  intro v
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1
  rw [mul_pow,←real_inner_self_eq_norm_sq, lift_inner,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

def low (Y:A→S)(D:A→Fin m→X)(Z:A→X)(η:Fin m→ℝ)(i:Fin m)(p:ℝ)(z:(A×X)×X):=
  let B:=inflate (rows (D z.1.1)) (sp m) (gs m) (Z z.1.1) z.1.2
  ((Y z.1.1,B (ncol η i)),obs B (ldir η) (act η) 0 p ((rho η)⁻¹^2) z.2)

def high (Y:A→S)(D:A→Fin m→X)(Z:A→X)(η:Fin m→ℝ)(v:ℝ)(z:A×X):=
  let σ:=spareGain (spareCompletion η) (Fin.last m) (gain v)
  ((Y z.1,D z.1),σ • Z z.1+√(1-σ^2) • z.2)

/-- All three literal rows are normalized as in the physical entropy
derivative, including the factor β on its third component. -/
def yrow (η:Fin m→ℝ)(i:Fin m)(R E:A→W)(a:A):X:=
  (1/2:ℝ) • (read (init i) (R a)-read (act η) (E a))
def nrow (η:Fin m→ℝ)(i:Fin m)(dn:C m)(R E:A→W)(a:A):X:=
  read (ncol η i) (R a)+read dn (E a)
def orow (η:Fin m→ℝ)(de:C m)(p:ℝ)(R E:A→W)(a:A):X:=
  gain p • (read (act η) (R a)+read de (E a))

private theorem collect (r₁ r₂ r₃ e₁ e₂ e₃ R E:ℝ):
    (2*(r₁^2*R+e₁^2*E)+2*(r₂^2*R+e₂^2*E))+2*(r₃^2*R+e₃^2*E)=
    2*(r₁^2+r₂^2+r₃^2)*R+2*(e₁^2+e₂^2+e₃^2)*E:=by ring

set_option maxHeartbeats 650000 in
omit [MeasurableSpace A] in
private theorem assemble (G:(A→X)→ℝ)(R E:A→W)(RR EE:ℝ)(η:Fin m→ℝ)(i:Fin m)(dn de:C m)(p:ℝ)
    (each:∀(U V:W→L[ℝ]X)(r v:ℝ),‖U‖≤r→‖V‖≤v→
      G (fun a=>U (R a)+V (E a))≤2*(r^2*RR+v^2*EE)):
    G (yrow η i R E)+G (nrow η i dn R E)+G (orow η de p R E)≤
      2*(((1/2:ℝ)*‖init i‖)^2+‖ncol η i‖^2+(|gain p| *‖act η‖)^2)*RR+
      2*(((1/2:ℝ)*‖act η‖)^2+‖dn‖^2+(|gain p| *‖de‖)^2)*EE:=by
  have a:=each ((1/2:ℝ) • read (init i)) ((-(1/2:ℝ)) • read (act η)) ((1/2:ℝ)*‖init i‖) ((1/2:ℝ)*‖act η‖)
    (by rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)];exact mul_le_mul_of_nonneg_left (read_norm _) (by norm_num))
    (by rw [norm_smul,norm_neg,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/2)];exact mul_le_mul_of_nonneg_left (read_norm _) (by norm_num))
  have b:=each (read (ncol η i)) (read dn) _ _ (read_norm _) (read_norm _)
  have c:=each (gain p • read (act η)) (gain p • read de) (|gain p| *‖act η‖) (|gain p| *‖de‖)
    (by rw [norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_left (read_norm _) (abs_nonneg _))
    (by rw [norm_smul,Real.norm_eq_abs];exact mul_le_mul_of_nonneg_left (read_norm _) (abs_nonneg _))
  have ya:yrow η i R E=fun a=>((1/2:ℝ) • read (init i)) (R a)+((-(1/2:ℝ)) • read (act η)) (E a):=by
    funext a;simp [yrow,sub_eq_add_neg]
  have oc:orow η de p R E=fun a=>(gain p • read (act η)) (R a)+(gain p • read de) (E a):=by
    funext a;simp [orow,smul_add]
  change G (yrow η i R E)+G (fun a=>read (ncol η i) (R a)+read dn (E a))+G (orow η de p R E)≤_
  calc
    _ = G (fun a=>((1/2:ℝ) • read (init i)) (R a)+((-(1/2:ℝ)) • read (act η)) (E a))+
        G (fun a=>read (ncol η i) (R a)+read dn (E a))+
        G (fun a=>(gain p • read (act η)) (R a)+(gain p • read de) (E a)):=
      congrArg₂ (·+·) (congrArg (fun z=>G z+G (nrow η i dn R E)) ya) (congrArg G oc)
    _ ≤ _ := (add_le_add (add_le_add a b) c).trans_eq (collect ((1/2)*‖init i‖) ‖ncol η i‖ (|gain p| *‖act η‖) ((1/2)*‖act η‖) ‖dn‖ (|gain p| *‖de‖) RR EE)


set_option maxHeartbeats 1200000 in
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(mY:Measurable Y)
    (D:A→Fin m→X)(mD:Measurable D)
    (Z:A→X)(mZ:Measurable Z)(η:Fin m→ℝ)(i:Fin m)(hm:∑j,(η j)^2≤1/128)
    (R E:A→W)(mR:Measurable R)(mE:Measurable E)(iR:MemLp R 2 μ)(iE:MemLp E 2 μ)
    (dn de:C m){p:ℝ}(hp:10≤p):
    let P:=(μ.prod γ).prod γ
    let O:=low Y D Z η i p
    let B:=high Y D Z η (p+2)
    let G:=fun f:A→X=>cost P O (fun z=>f z.1.1)
    let RR:=cost (μ.prod γ) B (fun z=>R z.1)
    let EE:=cost (μ.prod γ) B (fun z=>E z.1)
    G (yrow η i R E)+G (nrow η i dn R E)+G (orow η de p R E)≤
      2*(((1/2:ℝ)*‖init i‖)^2+‖ncol η i‖^2+(|gain p| *‖act η‖)^2)*RR+
      2*(((1/2:ℝ)*‖act η‖)^2+‖dn‖^2+(|gain p| *‖de‖)^2)*EE:=by
  intro P O B G RR EE
  have mB:Measurable B:=by
    let σ:=spareGain (spareCompletion η) (Fin.last m) (gain (p+2))
    exact ((mY.comp measurable_fst).prodMk (mD.comp measurable_fst)).prodMk
      (((mZ.comp measurable_fst).const_smul σ).add (measurable_snd.const_smul (sqrt (1-σ^2))))
  have hr:0≤RR:=integral_nonneg fun _=>sq_nonneg _
  have he:0≤EE:=integral_nonneg fun _=>sq_nonneg _
  have each (U V:W→L[ℝ]X)(r v:ℝ)(ur:‖U‖≤r)(uv:‖V‖≤v):
      G (fun a=>U (R a)+V (E a))≤2*(r^2*RR+v^2*EE):=by
    let f:=fun a=>U (R a)+V (E a)
    have mf:Measurable f:=(U.continuous.measurable.comp mR).add (V.continuous.measurable.comp mE)
    have fi:MemLp f 2 μ:=(U.comp_memLp' iR).add (V.comp_memLp' iE)
    have hh:=VisitTerminalNativeRows.actual μ Y mY η i hm D mD Z mZ f mf fi
      (h:=0) (by norm_num) (by norm_num) hp (by norm_num)
    have up:=V0903ClockRemainderCost.two (μ.prod γ) B mB (fun z=>R z.1) (fun z=>E z.1)
      (iR.comp_fst γ) (iE.comp_fst γ) U V
    have b1:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ur 2) hr
    have b2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) uv 2) he
    change G f≤cost (μ.prod γ) B (fun z=>f z.1) at hh
    change cost (μ.prod γ) B (fun z=>f z.1)≤2*(‖U‖^2*RR+‖V‖^2*EE) at up
    exact hh.trans (up.trans (mul_le_mul_of_nonneg_left (add_le_add b1 b2) (by norm_num)))
  exact assemble G R E RR EE η i dn de p each

end
end ColdStartV13.V0903ClockRemainderSpare
#assert_standard_axioms ColdStartV13.V0903ClockRemainderSpare.actual
