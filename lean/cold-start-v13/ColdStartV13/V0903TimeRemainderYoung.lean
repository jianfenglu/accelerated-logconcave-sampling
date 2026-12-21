import ColdStartV13.V0903TimeProjectedError
import Mathlib.MeasureTheory.Integral.Bochner.Basic
namespace ColdStartV13.V0903TimeRemainderYoung
open MeasureTheory Real
open scoped ENNReal
noncomputable section
variable {A X B:Type*}[MeasurableSpace A][MeasurableSpace B][NormedAddCommGroup X][InnerProductSpace ℝ X]
local notation "ip" => inner ℝ
/-- Charge all three signed corrections at once. The conditional row
sizes are exactly the ones priced by finite-spare Jensen; no upper
unit-precision norm is substituted for any of them. -/
theorem one (P:Measure A)(u v w g h k:A→X)
    (u₂:MemLp u 2 P)(v₂:MemLp v 2 P)(w₂:MemLp w 2 P)(g₂:MemLp g 2 P)(h₂:MemLp h 2 P)(k₂:MemLp k 2 P):
    |∫x,ip (u x) (g x)+ip (v x) (h x)+ip (w x) (k x) ∂P|≤
    (1/2:ℝ)*((∫x,‖u x‖^2+‖v x‖^2 ∂P)+(∫x,‖w x‖^2 ∂P)+
      ((∫x,‖g x‖^2 ∂P)+(∫x,‖h x‖^2 ∂P)+(∫x,‖k x‖^2 ∂P))) := by
  let l:=fun x=>ip (u x) (g x)+ip (v x) (h x)+ip (w x) (k x)
  let r:=fun x=>(1/2:ℝ)*((‖u x‖^2+‖v x‖^2)+‖w x‖^2+((‖g x‖^2+‖h x‖^2)+‖k x‖^2))
  have sq {a:A→X}(a₂:MemLp a 2 P):Integrable (fun x=>‖a x‖^2) P:=(memLp_two_iff_integrable_sq_norm a₂.aestronglyMeasurable).mp a₂
  have iu:Integrable (fun x=>‖u x‖^2+‖v x‖^2) P:=(sq u₂).add (sq v₂)
  have ig:Integrable (fun x=>‖g x‖^2+‖h x‖^2) P:=(sq g₂).add (sq h₂)
  have i₁:Integrable (fun x=>‖u x‖^2+‖v x‖^2+‖w x‖^2) P:=iu.add (sq w₂)
  have i₂:Integrable (fun x=>‖g x‖^2+‖h x‖^2+‖k x‖^2) P:=ig.add (sq k₂)
  have ir:Integrable r P:=(((iu.add (sq w₂)).add (ig.add (sq k₂))).const_mul _)
  have point(x y:X):|ip x y|≤(1/2:ℝ)*(‖x‖^2+‖y‖^2):=(abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖x‖-‖y‖)])
  have e(x):|l x|≤r x:=by
    dsimp only [l,r]
    have h₁:=abs_add_le (ip (u x) (g x)) (ip (v x) (h x))
    have h₂:=abs_add_le (ip (u x) (g x)+ip (v x) (h x)) (ip (w x) (k x))
    linarith only [h₁,h₂,point (u x) (g x),point (v x) (h x),point (w x) (k x)]
  have ml:AEStronglyMeasurable l P:=
    ((u₂.aestronglyMeasurable.inner g₂.aestronglyMeasurable).add (v₂.aestronglyMeasurable.inner h₂.aestronglyMeasurable)).add
      (w₂.aestronglyMeasurable.inner k₂.aestronglyMeasurable)
  have li:Integrable l P:=ir.mono' ml (ae_of_all _ e)
  apply (abs_integral_le_integral_abs.trans (integral_mono li.abs ir e)).trans_eq
  dsimp only [r]
  rw [integral_const_mul,integral_add i₁ i₂,integral_add iu (sq w₂),
    integral_add ig (sq k₂),integral_add (sq g₂) (sq h₂)]

/-- Absorb the positional differences and momentum difference from the
precision derivative and the literal three-row projection coupon. Only
the physical score squares need canonical measurable representatives;
the g coupon may remain an upper bound on arbitrary versions. -/
theorem bracket (ρ:Measure B)(E:B→ℝ)(positions normal rows:B→ℝ≥0∞)
    (mp:Measurable positions)(mn:Measurable normal)
    (point:∀ᵐp ∂ρ,ENNReal.ofReal |E p|≤ENNReal.ofReal (1/2)*(positions p+normal p+rows p)):
    (∫⁻p,ENNReal.ofReal |E p| ∂ρ)≤ENNReal.ofReal (1/2)*
      ((∫⁻p,positions p ∂ρ)+(∫⁻p,normal p ∂ρ)+(∫⁻p,rows p ∂ρ)):=by
  apply (lintegral_mono_ae point).trans_eq
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left (show Measurable (fun p=>positions p+normal p) from mp.add mn) rows,lintegral_add_left mp normal]
end
end ColdStartV13.V0903TimeRemainderYoung
#assert_standard_axioms ColdStartV13.V0903TimeRemainderYoung.one
#assert_standard_axioms ColdStartV13.V0903TimeRemainderYoung.bracket
