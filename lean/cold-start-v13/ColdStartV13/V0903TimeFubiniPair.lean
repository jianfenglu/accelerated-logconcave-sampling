import ColdStartV13.VisitAdjointHilbertPair
import ColdStartV13.V0903TimeJointDomain
namespace ColdStartV13.V0903TimeFubiniPair
open MeasureTheory Real Set
open scoped ENNReal
open OuterTableColumns (bracketMeasure)
open VisitPrecisionAverage (endPoint)
noncomputable section
variable {Z E:Type*}[MeasurableSpace Z][NormedAddCommGroup E][InnerProductSpace ℝ E]

/-- The rough full momentum is needed only once, and is never charged
in the final bound: expand the signed difference into two products.
This permits the Fubini bound to use the actual discarded normal
square from the independent precision identity. -/
theorem fixed (P:Measure Z)(u x w v:Z→E)(u₂:MemLp u 2 P)(x₂:MemLp x 2 P)(w₂:MemLp w 2 P)(v₂:MemLp v 2 P)
    {β:ℝ}(hb:(1/2:ℝ)≤β):
    |(∫z,inner ℝ (u z) (w z) ∂P)/β-(∫z,inner ℝ (x z) (v z) ∂P)/β|≤
      ((∫z,‖u z-x z‖^2 ∂P)+(∫z,‖x z‖^2 ∂P))+
        ((∫z,‖w z-v z‖^2 ∂P)+(∫z,‖w z‖^2 ∂P)) := by
  have pair(f g:Z→E)(a:MemLp f 2 P)(b:MemLp g 2 P):
      2*|∫z,inner ℝ (f z) (g z) ∂P|≤(∫z,‖f z‖^2 ∂P)+(∫z,‖g z‖^2 ∂P):=by
    let F:=∫z,‖f z‖^2 ∂P
    let G:=∫z,‖g z‖^2 ∂P
    have f0:0≤F:=integral_nonneg (fun _=>sq_nonneg _)
    have g0:0≤G:=integral_nonneg (fun _=>sq_nonneg _)
    have h:= (VisitAdjointHilbertPair.inner_pair_energy P f g a b).2
    change |∫z,inner ℝ (f z) (g z) ∂P|≤sqrt F*sqrt G at h
    change _≤F+G
    nlinarith only [h,sq_nonneg (sqrt F-sqrt G),sq_sqrt f0,sq_sqrt g0]
  let U:=fun z=>u z-x z
  let W:=fun z=>w z-v z
  let a:=∫z,inner ℝ (U z) (w z) ∂P
  let b:=∫z,inner ℝ (x z) (W z) ∂P
  have da:=u₂.sub x₂
  have dw:=w₂.sub v₂
  have eq: (∫z,inner ℝ (u z) (w z) ∂P)-(∫z,inner ℝ (x z) (v z) ∂P)=a+b := by
    rw [←integral_sub (VisitAdjointHilbertPair.inner_pair_energy P u w u₂ w₂).1 (VisitAdjointHilbertPair.inner_pair_energy P x v x₂ v₂).1]
    dsimp only [a,b]
    rw [←integral_add (VisitAdjointHilbertPair.inner_pair_energy P U w da w₂).1 (VisitAdjointHilbertPair.inner_pair_energy P x W x₂ dw).1]
    apply integral_congr_ae
    exact ae_of_all _ (fun z=>by simp only [U,W,inner_sub_left,inner_sub_right];ring)
  have p:0<β:=by linarith only [hb]
  rw [←sub_div,eq,abs_div,abs_of_pos p]
  refine (div_le_div_of_nonneg_right (abs_add_le a b) p.le).trans ?_
  have bound (a:ℝ):|a|/β≤2*|a|:=(div_le_iff₀ p).2 (by nlinarith only [mul_nonneg (abs_nonneg a) (sub_nonneg.mpr hb)])
  rw [add_div]
  have aBound:=pair U w da w₂
  have bBound:=pair x W x₂ dw
  change 2*|a|≤_ at aBound
  change 2*|b|≤_ at bBound
  linarith only [bound a,bound b,aBound,bBound]

/-- Uniform precision integrability from the actual paired tests. A
single deterministic rough constant pays for the full normal square
on the actual precision support, while the other three bills only
need to hold in expectation. -/
theorem bracket {L B:ℝ}(hL:1≤L)(T:ℝ→ℝ)(pos x norm:ℝ→ℝ≥0∞)
    (mp:AEMeasurable pos (bracketMeasure L))(mx:AEMeasurable x (bracketMeasure L))
    (X₀ Y₀ Z₀:ℝ≥0∞)
    (fixed:∀p∈Ioc (10:ℝ) (endPoint L),ENNReal.ofReal |T p|≤(pos p+x p)+(norm p+ENNReal.ofReal B))
    (low:(∫⁻p,pos p ∂bracketMeasure L)≤X₀)(high:(∫⁻p,x p ∂bracketMeasure L)≤Y₀)
    (normal:(∫⁻p,norm p ∂bracketMeasure L)≤Z₀):
    (∫⁻p,ENNReal.ofReal |T p| ∂bracketMeasure L)≤(X₀+Y₀)+(Z₀+ENNReal.ofReal B) := by
  let P:=bracketMeasure L
  let :IsProbabilityMeasure P:=VisitBracketProbability.bracket_probability hL
  apply (lintegral_mono_ae ((V0903TimeJointDomain.precision_support L).mono fixed)).trans
  rw [lintegral_add_left' (show AEMeasurable (fun p=>pos p+x p) P from mp.add mx) _,
    lintegral_add_left' mp x,lintegral_add_right' norm (measurable_const (a:=ENNReal.ofReal B)).aemeasurable,
    lintegral_const,measure_univ,mul_one]
  exact add_le_add (add_le_add low high) (add_le_add normal le_rfl)
end
end ColdStartV13.V0903TimeFubiniPair
#assert_standard_axioms ColdStartV13.V0903TimeFubiniPair.fixed
#assert_standard_axioms ColdStartV13.V0903TimeFubiniPair.bracket
