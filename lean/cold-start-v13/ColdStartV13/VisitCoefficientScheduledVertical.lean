import ColdStartV13.VisitCoefficientScheduledSparePosition
import ColdStartV13.VisitCoefficientGaussianPrimitive
import ColdStartV13.VisitCoefficientSpareViaPosition
import ColdStartV13.VisitCoefficientSpareEndpointError
import ColdStartV13.VisitCoefficientPhysicalCube
import ColdStartV13.VisitFreshSkewBounds
import ColdStartV13.ClockScheduledHstarPrice
import ColdStartV13.VisitGaussianZeroMismatch
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
open private ColdStartV13.LocalZeroGainClock.value_smooth from ColdStartV13.LocalZeroGainClock
namespace ColdStartV13.VisitCoefficientScheduledVertical
open Set ColdStartV13.Quadrature MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableBounds
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitController
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ScheduledComparisonLaw
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable ColdStartV13.LocalZeroGainBlock
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitGaussianTerminalStencil ColdStartV13.VisitGaussianPhysicalB
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.RegSpacePathForces
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.VisitArrayConditioning
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel ColdStartV13.CurvatureBridge
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.VisitGaussianLocalMismatch ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.VisitCoefficientPhysicalCube ColdStartV13.VisitCoefficientSpareEndpointError
open ColdStartV13.GainSkewScalar ColdStartV13.GainActualForwardClock ColdStartV13.VisitClockCancellation
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitCoefficients ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitCoefficientSpareViaPosition ColdStartV13.QuadratureError
open ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.QuadratureTensor ColdStartV13.ComparisonTableBounds ColdStartV13.LocalZeroGainClock
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (B:ℕ) (hB:B+3≤C.A)
    (hd:(d:ℝ)≤(2:ℝ)^C.L):
    let R:=C.q^2
    let s:=endpoint R
    let F:=scaledPotential C.U C.a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let ε₀:=((2:ℝ)^C.L)⁻¹
    ∃ Y Q:Cube C.p→X→Path,
      (∀j y,Y j y=affine r (tAt C.p R j) (θAt C.p R C.L j) y+orderedOp r (tAt C.p R j) (θAt C.p R C.L j) (Q j y)) ∧
      (∀j y u,Q j y u=posteriorForce F (width r (tAt C.p R j) (θAt C.p R C.L j) u) (Y j y u)) ∧
      ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E, (∀w,φ w=S (x,w) s) ∧
      (∀y,S y 0=y.2 ∧ ∀v∈Icc 0 s,HasDerivWithinAt (S y) (-r • axisForce μ F r y.1 v (S y v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun z:E×E=>(1/2:ℝ) • (M z.1 z.2,meanForce μ F r x-axisForce μ F r x s (φ z.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) Γ Γ ∧ (∀z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let Rφ:=fun v (z:E×E)=>meanForce μ F r x-axisForce μ F r x s (φ (Ψ v z).1)
        let D:=fun z=>deriv (fun v=>clock true true C.frame hr hr1 x v z) u-(1/2:ℝ) • Rφ u z
        let δC:=fun (i:Clock C.p) z=>fittedC C.frame hr hr1 (node ((2^C.p)^2) i) (x,z)-φ (Ψ (node ((2^C.p)^2) i) z).1
        let V₀:=fun z:E×E=>fittedG C.frame hr hr1 u (x,z)-(Ψ u z).2
        let K:=sqrt (ε₀^B)+(C.a*(r*s))*(∑i:Clock C.p,rms Γ (δC i))
        (MemLp D 2 Γ ∧ rms Γ D≤K) ∧ MemLp V₀ 2 Γ ∧ rms Γ V₀≤u*K := by
  intro R s F μ Γ ε₀
  obtain ⟨Y,Q,hY,hQ,S,φ,he,hS,Ψ,h0,H⟩:=VisitCoefficientScheduledSparePosition.actual C hr hr1 x B hB hd
  refine ⟨Y,Q,hY,hQ,S,φ,he,hS,Ψ,h0,?_⟩
  let P:=fun v (z:E×E)=>fittedG C.frame hr hr1 v (x,z)-(Ψ v z).2
  let f:=axisForce μ F r x s
  let V:=fun v (z:E×E)=>deriv (fun t=>fittedG C.frame hr hr1 t (x,z)) v-(1/2:ℝ) • (meanForce μ F r x-f (φ (Ψ v z).1))
  let δC:=fun (i:Clock C.p) z=>fittedC C.frame hr hr1 (node ((2^C.p)^2) i) (x,z)-φ (Ψ (node ((2^C.p)^2) i) z).1
  let K:=sqrt (ε₀^B)+(C.a*(r*s))*(∑i:Clock C.p,rms Γ (δC i))
  have h90:90≤C.A:=by have:=C.hA;omega
  have hqr:=C.frame.q_ceil
  have hR:0<R:=sq_pos_of_pos C.frame.q_pos
  have ht:0<1-R^2:=by nlinarith only [mul_self_le_mul_self hR.le hqr]
  have hs:0<s:=sqrt_pos.mpr ht
  have hs1:s<1:=by nlinarith only [show s^2=1-R^2 from Real.sq_sqrt ht.le,sq_pos_of_pos hR,hs]
  have hφ:=(VisitFreshSkewBounds.native C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hs1 S hS x φ he).2.1
  obtain ⟨_,hf⟩:=gain_lip C hr hr1 x
  have hK:0≤K:=add_nonneg (sqrt_nonneg _) (mul_nonneg (mul_nonneg C.pars.1.le (mul_nonneg hr.le hs.le)) (Finset.sum_nonneg (fun _ _=>ENNReal.toReal_nonneg)))
  have mV v (hv:v∈Icc (0:ℝ) 1) : MemLp (V v) 2 Γ ∧ rms Γ (V v)≤K := by
    have hh:=(H v hv).2.2
    refine ⟨hh.1,hh.2.trans ?_⟩
    change _ ≤ sqrt (ε₀^B)+(C.a*(r*s))*(∑i:Clock C.p,rms Γ (δC i))
    apply add_le_add_right;apply mul_le_mul_of_nonneg_left _ (mul_nonneg C.pars.1.le (mul_nonneg hr.le hs.le))
    apply Finset.sum_le_sum;intro i _
    have hvalue:|value ((2^C.p)^2) v i|≤2:=(abs_coordinate_le_row _ _).trans (value_bound _ (by positivity) hv)
    have hwt:|(1/2:ℝ)*value ((2^C.p)^2) v i|≤1:=by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)];linarith
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hwt
  have hP0(z:E×E):P 0 z=0:=by
    change (phi0 C.frame hr hr1 0 (x,z)).2-(Ψ 0 z).2=0
    rw [phi0_zero,h0,sub_self]
  have hPD v (hv:v∈Icc (0:ℝ) 1) z:HasDerivAt (fun t=>P t z) (V v z) v := by
    have hvG:HasDerivAt (fun t=>(Ψ t z).2) ((1/2:ℝ) • (meanForce μ F r x-f (φ (Ψ v z).1))) v :=
       (ContinuousLinearMap.snd ℝ E E).hasFDerivAt.comp_hasDerivAt v ((H v hv).2.1 z)
    exact ((fittedG_hasDerivAt C.frame hr hr1 v (x,z)).differentiableAt.hasDerivAt).sub hvG
  have ans z:ContinuousOn (fun v=>V v z) (Icc (0:ℝ) 1):=by
    have cg(j:Cube C.p):Continuous (fun v=>gRate C.p v j):=by
      have cv:Continuous (fun v=>value ((2^C.p)^2) v j.1):=(ColdStartV13.LocalZeroGainClock.value_smooth _ _).continuous
      exact ((cv.mul continuous_const).mul continuous_const).sub ((cv.mul continuous_const).mul continuous_const)
    have dG:Continuous (fun v=>deriv (fun w=>fittedG C.frame hr hr1 w (x,z)) v):=by
      have hEq:(fun v=>deriv (fun w=>fittedG C.frame hr hr1 w (x,z)) v)=(fun v=>(1/2:ℝ) • ∑j,gRate C.p v j • actualForce C.frame hr hr1 (x,z) j):=
        funext (fun v=>(fittedG_hasDerivAt C.frame hr hr1 v (x,z)).deriv)
      rw [hEq]
      exact (continuous_const : Continuous (fun _:ℝ=>(1/2:ℝ))).smul (continuous_finsetSum Finset.univ (fun (j:Cube C.p) _=>(cg j).smul (continuous_const : Continuous (fun _:ℝ=>actualForce C.frame hr hr1 (x,z) j))))
    have hp:ContinuousOn (fun v=>Ψ v z) (Icc (0:ℝ) 1):=fun v hv=>((H v hv).2.1 z).continuousAt.continuousWithinAt
    have cQ:ContinuousOn (fun v=>f (φ (Ψ v z).1)) (Icc (0:ℝ) 1):=hf.continuous.comp_continuousOn (hφ.continuous.comp_continuousOn hp.fst)
    have ca:ContinuousOn (fun _:ℝ=>meanForce μ F r x) (Icc (0:ℝ) 1):=continuousOn_const
    have ch:ContinuousOn (fun _:ℝ=>(1/2:ℝ)) (Icc (0:ℝ) 1):=continuousOn_const
    exact dG.continuousOn.sub (ch.smul (ca.sub cQ))
  have hrow v (hv:v∈Icc (0:ℝ) 1):=VisitFreshFittedClock.rows h90 C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode true true x hv
  have mM v (hv:v∈Icc (0:ℝ) 1):Measurable (V v):=by
    have c1:Measurable (fun z:E×E=>deriv (fun t=>fittedG C.frame hr hr1 t (x,z)) v):=(hrow v hv).2.1.continuous.measurable
    have mQ:Measurable (fun z:E×E=>f (φ (Ψ v z).1)):=hf.continuous.measurable.comp (hφ.continuous.measurable.comp (measurable_fst.comp (H v hv).1.measurable))
    have ma:Measurable (fun _:E×E=>meanForce μ F r x):=measurable_const
    have mh:Measurable (fun _:E×E=>(1/2:ℝ)):=measurable_const
    exact c1.sub (mh.smul (ma.sub mQ))
  have mP v (hv:v∈Icc (0:ℝ) 1):Measurable (P v):=by
    have h1:Measurable (fun z:E×E=>fittedG C.frame hr hr1 v (x,z)):=(hrow v hv).1.continuous.measurable
    exact h1.sub (measurable_snd.comp (H v hv).1.measurable)
  intro u hu
  exact ⟨(H u hu).1,(H u hu).2.1,mV u hu,
    VisitCoefficientGaussianPrimitive.actual Γ P V K hK hP0 hPD ans mM mP mV u hu⟩
end
end ColdStartV13.VisitCoefficientScheduledVertical
#print axioms ColdStartV13.VisitCoefficientScheduledVertical.actual

