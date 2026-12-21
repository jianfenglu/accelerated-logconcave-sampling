import ColdStartV13.VisitTerminalMixedSignedCoordinates
import ColdStartV13.VisitTerminalIntegratedPhysicalBracket
namespace ColdStartV13.VisitTerminalNormalizedIntegratedSigned
open MeasureTheory ProbabilityTheory InnerProductSpace ContinuousLinearMap Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitPositionMixedScore (posScore momScore)
open ColdStartV13.VisitTerminalLiteralMixedTrace (dx dO)
open ColdStartV13.VisitTerminalMixedSignedCoordinates
open ColdStartV13.VisitGeneralSideFrame
open ColdStartV13.VisitTerminalRowLikelihood (var post)
open ColdStartV13.VisitTerminalPairedRow (dens)
open ColdStartV13.VisitTerminalNativeConservativeMass (mass)
open ColdStartV13.VisitTerminalKernelContinuity
open ColdStartV13.VisitTerminalTwoMomentumAdjoints (d)
open ColdStartV13.VisitTerminalActualScalarTransport (normal)
open ColdStartV13.VisitTerminalPaidPhysical (position current_field curr slope)
open ColdStartV13.VisitTerminalPaidField
open scoped ContDiff RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 1100000
variable {I A:Type*}[Fintype I][MeasurableSpace A]
local notation "X" => V I
local notation "S" => X×X
local notation "B" => (std (I:=I))

private theorem coord (f:S→X)(m:X)(y o s:X)(b:ℝ)(hf:Differentiable ℝ f):
    d (fun o=>b*⟪f (y,o),m⟫_ℝ) s o=b*⟪dO f (y,o) s,m⟫_ℝ:=by
  let K:=innerSL ℝ m
  have hn:HasFDerivAt (fun x=>f (y,x)) (dO f (y,o)) o:=
    (((hf (y,o)).hasFDerivAt.comp o ((hasFDerivAt_const y o).prodMk
      (hasFDerivAt_id o))).differentiableAt).hasFDerivAt
  have hs:HasFDerivAt (fun x=>b*⟪f (y,x),m⟫_ℝ) (b • (K.comp (dO f (y,o)))) o:=by
    simpa only [K,Function.comp_apply,innerSL_apply_apply,real_inner_comm m] using ((K.hasFDerivAt.comp o hn).const_mul b)
  rw [d,hs.fderiv,smul_apply,comp_apply,smul_eq_mul]
  change b*⟪m,dO f (y,o) s⟫_ℝ=_
  rw [real_inner_comm m]

/-- The actual integrated row-derivative is evaluated in the same signed
#89 frame. It uses the pointwise smooth position/momentum/velocity versions
already identified on the same law, and the original conditional covariance
(the Y derivative of that same velocity). No magnitude estimate is assumed. -/
theorem actual (D:Frame I I)(hid:D.N=(fun _=>ContinuousLinearMap.id ℝ X))
    (upper p:ℝ)(hL:ContDiff ℝ 2 (D.lo upper p))(hf:Differentiable ℝ (D.φ p))
    (μ:Measure A)[IsProbabilityMeasure μ](R:A→X×X)(hR:Measurable R)(y:X)
    {β χ h:ℝ}(hβ:β≠0)(hv:0<var β χ p h)
    (U:I→A→ℝ)(mU:∀i,Measurable (U i))(lU:∀i,All μ (U i))
    (iU:∀i,Integrable (fun a=>(1+‖R a‖)^2*|U i a|) μ)
    (iR:Integrable (fun a=>(1+‖R a‖)^2) μ)
    (hX:∀i,All μ (VisitTerminalPaidField.input β h R i))
    (hV:∀j:I,All μ (slope (b:=β) (χ:=χ) (p:=p) (h:=h) R (B j)))
    (eU:∀i o,post μ R β χ p h o (U i)=⟪posScore (D.lo upper p) (y,o),B i⟫_ℝ)
    (eW:∀i o,⟪B i,o⟫_ℝ+normal μ R β χ p h (B i) o=⟪momScore (D.lo upper p) (y,o),B i⟫_ℝ)
    (eV:∀j o,curr (b:=β) (χ:=χ) (p:=p) (h:=h) μ R (fun _=>1) (B j) o=
      β*⟪D.φ p (y,o),B j⟫_ℝ)
    (eC:∀i j o,curr (b:=β) (χ:=χ) (p:=p) (h:=h) μ R (U i) (B j) o-
      post μ R β χ p h o (U i)*curr (b:=β) (χ:=χ) (p:=p) (h:=h) μ R (fun _=>1) (B j) o =
      β*⟪dx (D.φ p) (y,o) (B i),B j⟫_ℝ):
    let ν:=observation μ R β χ p h
    β⁻¹*(∑i:I,∫o:X,deriv (fun t:ℝ=>mass μ R (U i) β χ p t o*
      (⟪B i,o⟫_ℝ+normal μ R β χ p t (B i) o)) h)=
      ∫o,⟪posScore (D.lo upper p) (y,o),D.φ p (y,o)⟫_ℝ+D.pay upper p (y,o) ∂ν:=by
  intro ν
  let L:=D.lo upper p
  let u:=fun i o=>post μ R β χ p h o (U i)
  let v:=fun j=>curr (b:=β) (χ:=χ) (p:=p) (h:=h) μ R (fun _=>1) (B j)
  let H:=fun i j=>curr (b:=β) (χ:=χ) (p:=p) (h:=h) μ R (U i) (B j)
  let w:=fun i o=>⟪B i,o⟫_ℝ+normal μ R β χ p h (B i) o
  let R₀:=fun i (o:X)=>∑j:I,
    (⟪B i,B j⟫_ℝ*u i o*v j o+d (w i) (B j) o*(H i j o-u i o*v j o)+d (u i) (B j) o*d (v j) (B i) o)
  have e(i:I):(∫o:X,deriv (fun t:ℝ=>mass μ R (U i) β χ p t o*
       (⟪B i,o⟫_ℝ+normal μ R β χ p t (B i) o)) h)=∫o,R₀ i o ∂ν:=by
    have H₀:=VisitTerminalIntegratedPhysicalBracket.physical μ R hR B (U i)
      (mU i) (lU i) (iU i) iR hX hV hv (B i)
    dsimp only at H₀
    simpa only [R₀,u,v,H,w,VisitTerminalIntegratedPhysicalBracket.true_normal μ R hR hv] using H₀
  have wDiff:Differentiable ℝ (momScore L):=(VisitPositionMixedScore.momScore_smooth L hL).differentiable_one
  have uDiff:Differentiable ℝ (posScore L):=(VisitPositionMixedScore.posScore_smooth L hL).differentiable_one
  have ew(i:I)(o s:X):d (w i) s o=⟪dO (momScore L) (y,o) s,B i⟫_ℝ:=by
    rw [show w i=(fun o=>1*⟪momScore L (y,o),B i⟫_ℝ) from funext (fun o=>by simpa only [one_mul] using eW i o)]
    simpa only [one_mul] using coord (momScore L) (B i) y o s 1 wDiff
  have eu(i:I)(o s:X):d (u i) s o=⟪dO (posScore L) (y,o) s,B i⟫_ℝ:=by
    rw [show u i=(fun o=>1*⟪posScore L (y,o),B i⟫_ℝ) from funext (fun o=>by simpa only [one_mul] using eU i o)]
    simpa only [one_mul] using coord (posScore L) (B i) y o s 1 uDiff
  have ev(j:I)(o s:X):d (v j) s o=β*⟪dO (D.φ p) (y,o) s,B j⟫_ℝ:=by
    rw [show v j=(fun o=>β*⟪D.φ p (y,o),B j⟫_ℝ) from funext (eV j)]
    exact coord (D.φ p) (B j) y o s β hf
  have i0(i:I):Integrable (R₀ i) ν:=by
    refine integrable_finsetSum Finset.univ ?_
    intro j _
    have W:Field μ R β χ p h (w i):=by
      have e':w i=(fun o=>inner ℝ o (B i)+d (Real.log ∘ dens μ R β χ p h) (B i) o):=by
        funext o
        dsimp only [w]
        rw [VisitTerminalIntegratedPhysicalBracket.true_normal μ R hR hv,real_inner_comm (B i)]
      rw [e']
      exact .add (.coord _) (position μ R hR hv hX (B i))
    have U':Field μ R β χ p h (u i):=.kept (U i) (mU i) (lU i)
    have V':Field μ R β χ p h (v j):=current_field μ R hR hv _ measurable_const (fun _=>memLp_const _) (B j) (hV j)
    have H':Field μ R β χ p h (H i j):=current_field μ R hR hv _ (mU i) (lU i) (B j) (hV j)
    exact one (moments hR hv hX (.add (.add (.mul (.mul (.cnst _) U') V')
      (.mul (closed hR hv hX W _) (field_sub H' (.mul U' V'))))
      (.mul (closed hR hv hX U' _) (closed hR hv hX V' _))))
  simp_rw [e]
  rw [←integral_finsetSum _ (fun i _=>i0 i),←integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun o=>by
    change β⁻¹*(∑i:I,R₀ i o)=_
    have eU':∀i o,u i o=⟪posScore L (y,o),B i⟫_ℝ:=eU
    simpa only [R₀,ew,eu,unpaid,eU'] using
      (VisitTerminalMixedSignedCoordinates.frame D hid upper p hL hf (y,o) hβ
        (fun j=>v j o) (fun i j=>H i j o-u i o*v j o) (fun i j=>d (v j) (B i) o)
        (fun j=>eV j o) (fun i j=>eC i j o) (fun i j=>ev j o (B i))))
end
end ColdStartV13.VisitTerminalNormalizedIntegratedSigned
#print axioms ColdStartV13.VisitTerminalNormalizedIntegratedSigned.actual
