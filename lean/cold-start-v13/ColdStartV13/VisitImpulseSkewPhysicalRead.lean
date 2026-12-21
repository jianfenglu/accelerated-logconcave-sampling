import ColdStartV13.VisitImpulseLocalLeadingClock
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitCoefficientPhysicalPath
import ColdStartV13.LocalOutputClockEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus
/-! §6.5 pointwise Leibniz identity for the original p_A=(0,g z_β).
No quantitative fit hypothesis enters this identity or its output force
Hessian price. The weighted skew cancellation is applied to this exact
tested function on the physical conditional law. -/
namespace ColdStartV13.VisitImpulseSkewPhysicalRead
open Set Finset MeasureTheory InnerProductSpace Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitCoefficientReadJets
open ColdStartV13.VisitCoefficientFreshRefresh ColdStartV13.VisitCoefficientBlockExtraction
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientPhysicalPath
open ColdStartV13.VisitCoefficientEarlierCenters
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SmoothGibbsCurvature
open ColdStartV13.VisitShift ColdStartV13.GainSkewScalar ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalLeadingClock
open scoped ContDiff RealInnerProductSpace
noncomputable section
variable {p H d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E
local notation "A"=>ArraySpace (Total p H+1) d

/-- The two original coordinate insertions, with every other block fixed. -/
def put (j:Fin (size p H)):Z→L[ℝ]A:=
  (port (noise j).castSucc).comp (ContinuousLinearMap.fst ℝ E E)+
    (port (active j).castSucc).comp (ContinuousLinearMap.snd ℝ E E)

theorem adjoint_port {m:ℕ} (e:Fin m→ℝ) (j:Fin m) (w:E):
    (lift e).adjoint (port j w)=e j • w:=by
  ext i
  simp only [adjoint_apply_coord,port_at,PiLp.smul_apply,smul_eq_mul,mul_ite,mul_zero,
    sum_ite_eq']
  simp

/-- In particular the W column is physically zero, not approximated by
an independent draw. The derivative of the read tests only the G slot. -/
theorem original_pair_coeff (ζ:Reduction p H) (j:Fin (size p H)) (β s:ℝ) (v:Z):
    let e:=full β (localRetained ζ j s 1)
    (lift e).adjoint (put j v)=(s*reduced p H ζ j) • v.2:=by
  intro e
  have hw:e (noise j).castSucc=0:=zero_W ζ j s 1 β
  have hg:e (active j).castSucc=s*reduced p H ζ j:=by
    change full β (localRetained ζ j s 1) (active j).castSucc=s*reduced p H ζ j
    rw [full,Fin.lastCases_castSucc,localRetained,ite_eq_left rfl,one_mul,VisitCoefficientPhysicalPath.retained,active_read]
  change (lift e).adjoint (port (noise j).castSucc v.1+port (active j).castSucc v.2)=_
  rw [map_add,adjoint_port,adjoint_port,hw,hg,zero_smul,zero_add]

def rawMomentum (μ:Measure E) (β:ℝ) (ζ:Reduction p H) (j:Fin (size p H))
    (s:ℝ) (y:A) (w:Z):E:=
  (s*reduced p H ζ j) • z μ β (normalizedRead β (full β (localRetained ζ j s 1)) (y+put j w))

theorem read_jet (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (ζ:Reduction p H) (j:Fin (size p H)) (s:ℝ) (y:A) (w v:Z):
    let g:=s*reduced p H ζ j
    let h:=normalizedRead β (full β (localRetained ζ j s 1)) (y+put j w)
    fderiv ℝ (rawMomentum μ β ζ j s y) w v=g^2 • Q μ β h v.2:=by
  intro g h
  let e:=full β (localRetained ζ j s 1)
  let f:=fun a:A=>z μ β (normalizedRead β e a)
  let P:=put (d:=d) j
  have hI:HasFDerivAt (fun w:Z=>y+P w) P w:=P.hasFDerivAt.const_add y
  have hF:DifferentiableAt ℝ f (y+P w):=
    ((z_C1 μ hβ).differentiable one_ne_zero _).comp _ (normalizedRead β e).differentiableAt
  have he:HasFDerivAt (rawMomentum μ β ζ j s y)
      (g • (fderiv ℝ f (y+P w)).comp P) w:=
    (hF.hasFDerivAt.comp w hI).const_smul g
  rw [he.fderiv,smul_apply,ContinuousLinearMap.comp_apply]
  change g • fderiv ℝ (fun a=>z μ β (normalizedRead β e a)) (y+P w) (P v)=_
  rw [array_z_derivative μ hβ e]
  have he₀:(lift e).adjoint (P v)=g • v.2:=original_pair_coeff ζ j β s v
  change g • Q μ β h ((lift e).adjoint (P v))=_
  rw [he₀,map_smul,smul_smul,pow_two]

/-- This is the exact test in the weighted skew identity: the raw
pair density has no dependence on the clock time t, and the native
residual is evaluated on that same raw pair. -/
theorem tested_leibniz (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    {t:ℝ} (ht:t∈Icc (0:ℝ) 1)
    (μ:Measure E) [IsProbabilityMeasure μ] {β:ℝ} (hβ:β^2<1)
    (ζ:Reduction p H) (j:Fin (size p H)) (s:ℝ) (y:A) (w v:Z):
    let g:=s*reduced p H ζ j
    let h:=normalizedRead β (full β (localRetained ζ j s 1)) (y+put j w)
    let Sβ:=rawMomentum μ β ζ j s y
    let R:=fun q:Z=>localResidual C.frame hr hr1 t (x,q)
    fderiv ℝ (fun q=>inner ℝ (Sβ q) (R q)) w v=
      inner ℝ (Sβ w) (fderiv ℝ R w v)+inner ℝ (g^2 • Q μ β h v.2) (R w):=by
  intro g h Sβ R
  have hf:DifferentiableAt ℝ Sβ w:=by
    unfold Sβ rawMomentum
    have hA:DifferentiableAt ℝ (fun q:Z=>y+put (d:=d) j q) w:=
      (differentiableAt_const _).add (put (d:=d) j).differentiableAt
    exact (((z_C1 μ hβ).differentiable one_ne_zero _).comp w
      ((normalizedRead β (full β (localRetained ζ j s 1))).differentiableAt.comp w hA)).const_smul
        (s*reduced p H ζ j)
  have hA:90≤C.A:=by have:=C.hA;omega
  have hg:DifferentiableAt ℝ (dotRow C hr hr1 x true t) w:=
    (ColdStartV13.VisitFreshFittedClock.rows hA C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc
      C.hlip C.x₀ C.hmode true true x ht).2.1.differentiable (by simp) w
  have hP:DifferentiableAt ℝ (clockRow C hr hr1 x false t) w:=
    (pos_jets C hr hr1 x ht).1.differentiable one_ne_zero w
  have hR:DifferentiableAt ℝ R w:=by
    rw [show R=fun q=>(1/2:ℝ) • (q0 C r x-out C r x (clockRow C hr hr1 x false t q))-
      dotRow C hr hr1 x true t q from funext (residual_read C hr hr1 x t)]
    exact ((((smooth_out C hr x).differentiable one_ne_zero _).comp w hP).const_sub _ |>.const_smul (1/2:ℝ)).sub hg
  have hh:=HasFDerivAt.inner ℝ hf.hasFDerivAt hR.hasFDerivAt
  change HasFDerivAt (fun q=>inner ℝ (Sβ q) (R q)) _ w at hh
  rw [hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,fderivInnerCLM_apply,
    show fderiv ℝ Sβ w v=g^2 • Q μ β h v.2 from read_jet μ hβ ζ j s y w v]

/-- The actual local output H^{out} controls exactly the adjoint square
needed for g Df* z_β. The nonlinear fit only chooses the read position;
the force derivative with respect to its argument is the true one. -/
theorem output_square (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x u w:E):
    let θ:=endpoint (C.q^2)
    let y:=x+(r*θ) • u
    let μ:=gibbs (scaledPotential C.U C.a)
    ‖(fderiv ℝ (out C r x) u).adjoint w‖^2≤C.a*r^2*smoothHessian μ (r*C.q^2) y w w:=by
  intro θ y μ
  let ρ:=r*C.q^2
  let F:=meanForce μ (scaledPotential C.U C.a)
  let T:=fderiv ℝ (F ρ) y
  let Hout:=smoothHessian μ ρ y w w
  have hq:0<C.q:=C.frame.q_pos
  have hqq:=C.frame.q_ceil
  have hρ:0<ρ:=mul_pos hr (sq_pos_of_pos hq)
  have hρ1:ρ≤1:=(mul_le_of_le_one_right hr.le (hqq.trans (by norm_num))).trans hr1
  have hw':‖T.adjoint w‖^2≤C.a*Hout:=
    LocalOutputClockEnergy.actual_meanForce_adjoint_energy C.hk C.pars.1 hρ hρ1 C.hU C.hsc C.hlip C.x₀ C.hmode y w
  have ht:0≤θ:=sqrt_nonneg _
  have ht1:θ≤1:=VisitGrid.endpoint_le_one _
  have hrθ:r*θ≤r:=mul_le_of_le_one_right hr.le ht1
  have hs:sqrt (1-θ^2)=C.q^2:=(local_clock_gain (sq_pos_of_pos hq) hqq).2.2
  have hf:out C r x=fun a=>F ρ (x+(r*θ) • a):=by
    funext a
    change F (r*sqrt (1-θ^2)) (x+(r*θ) • a)=F ρ (x+(r*θ) • a)
    rw [hs]
  have hAff:HasFDerivAt (fun a:E=>x+(r*θ) • a) ((r*θ) • ContinuousLinearMap.id ℝ E) u:=
    ((hasFDerivAt_id u).const_smul (r*θ)).const_add x
  have hT:DifferentiableAt ℝ (F ρ) y:=
    (ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode ρ hρ 1).differentiable one_ne_zero y
  have hD:fderiv ℝ (out C r x) u=(r*θ) • T:=by
    rw [hf]
    change fderiv ℝ (F ρ ∘ fun a=>x+(r*θ) • a) u=(r*θ) • T
    rw [(hT.hasFDerivAt.comp u hAff).fderiv]
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.comp_apply,smul_apply,ContinuousLinearMap.id_apply,map_smul,T]
  have hadj:((r*θ) • T).adjoint w=(r*θ) • T.adjoint w:=by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left,smul_apply,real_inner_smul_right,real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
  rw [hD,hadj,norm_smul,Real.norm_of_nonneg (mul_nonneg hr.le ht),mul_pow]
  exact ((mul_le_mul_of_nonneg_left hw' (sq_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hr.le ht) hrθ 2)
      ((sq_nonneg _).trans hw'))).trans_eq (by ring)
end
end ColdStartV13.VisitImpulseSkewPhysicalRead
#print axioms ColdStartV13.VisitImpulseSkewPhysicalRead.read_jet
#print axioms ColdStartV13.VisitImpulseSkewPhysicalRead.tested_leibniz
#print axioms ColdStartV13.VisitImpulseSkewPhysicalRead.output_square
