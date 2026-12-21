import ColdStartV13.VisitCoefficientLocalGPrecision
import ColdStartV13.VisitCoefficientLocalZeroResidual
import ColdStartV13.VisitCoefficientLightOrbitUnique
import ColdStartV13.VisitCoefficientLocalCPrecision
import ColdStartV13.VisitCoefficientScheduledVertical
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
namespace ColdStartV13.VisitCoefficientGaussianResidualPrice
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
open ColdStartV13.VisitCoefficientLightOrbitUnique ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitCoefficientLocalGPrecision ColdStartV13.ClockScheduledTableAddresses
open scoped ContDiff ENNReal NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


theorem rms_sq {Ω F:Type} [MeasurableSpace Ω] [NormedAddCommGroup F] (μ:Measure Ω) (f:Ω→F) (hf:MemLp f 2 μ):
    (∫z,‖f z‖^2 ∂μ)=(rms μ f)^2 := by
  have hz:0≤∫z,‖f z‖^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have hh:rms μ f=sqrt (∫z,‖f z‖^2 ∂μ):=by
    rw [rms,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_ofReal (Real.rpow_nonneg hz _),Real.sqrt_eq_rpow,one_div]
  rw [hh,sq_sqrt hz]

theorem actual (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (B:ℕ) (hB:B+3≤C.A)
    (T:(E×E)→ℝ→E) (φ:E≃E) (Φ:ℝ→(E×E)→E×E)
    (hT:ode C.U C.a r (endpoint (C.q^2)) T) (hφ:∀w,φ w=T (x,w) (endpoint (C.q^2)))
    (h0':∀z,Φ 0 z=z)
    (hΦ:∀v∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun t=>Φ t z)
      (vector C.U C.a r (endpoint (C.q^2)) x (1/2) T φ (Φ v z)) v)
    (e:ℝ) (he:0≤e):
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let ε₀:=((2:ℝ)^C.L)⁻¹
    let DC:=fun t (z:E×E)=>fittedC C.frame hr hr1 t (x,z)-φ (Φ t z).1
    (∀t∈Icc (0:ℝ) 1,MemLp (DC t) 2 Γ ∧ rms Γ (DC t)≤e)→
    ∀u∈Icc (0:ℝ) 1,let Rloc:=fun z:E×E=>localResidual C.frame hr hr1 u (x,z)
      MemLp Rloc 2 Γ ∧ (∫z,‖Rloc z‖^2 ∂Γ)≤2*((1/2:ℝ)*C.a)^2*e^2+2*(sqrt (ε₀^B)+e/4)^2 := by
  intro Γ ε₀ DC Hc u hu Rloc
  let R:=C.q^2
  let s:=endpoint R
  let F:=scaledPotential C.U C.a
  let μ:=gibbs F
  have h90:90≤C.A:=by have:=C.hA;omega
  have hR:0<R:=sq_pos_of_pos C.frame.q_pos
  have Hq:=C.frame.q_ceil
  have ht:0<1-R^2:=by nlinarith only [mul_self_le_mul_self hR.le Hq]
  have hs:0<s:=sqrt_pos.mpr ht
  have hs1:s<1:=by nlinarith only [show s^2=1-R^2 from Real.sq_sqrt ht.le,sq_pos_of_pos hR,hs]
  obtain ⟨S,ψ,hψ,hS,Ψ,h0,H⟩:=VisitFreshLocalResidual.actual h90 C.k16 rfl C.cut C.hk hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode x
  obtain ⟨eφ,eΨ⟩:=physical_unique C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hs1 x (1/2) S T ψ φ Ψ Φ hS hψ hT hφ h0 h0' (fun v hv z=>(H v hv).2.1 z) hΦ
  subst ψ
  let DH:=fun z:E×E=>deriv (fun v=>fittedG C.frame hr hr1 v (x,z)) u-
    (1/2:ℝ) • (meanForce μ F r x-axisForce μ F r x s (φ (Φ u z).1))
  let LH:=fun z:E×E=>(1/2:ℝ) • (meanForce μ F r x-axisForce μ F r x s (fittedC C.frame hr hr1 u (x,z)))-
     deriv (fun v=>fittedG C.frame hr hr1 v (x,z)) u
  have hl:Rloc=LH:=funext (fun z=>VisitCoefficientLocalZeroResidual.physical_read C hr hr1 x u z)
  have Hd:=universal C hr hr1 x B hB T φ Φ hT hφ h0' hΦ e he (fun i=>(Hc _ (node_mem_unitInterval ((2^C.p)^2) i.val)).2) u hu
  have hd:MemLp DH 2 Γ ∧ rms Γ DH≤sqrt (ε₀^B)+e/4:=Hd.1
  have HH:=(H u hu).2.2
  change MemLp LH 2 Γ ∧ (∫z,‖LH z‖^2 ∂Γ)≤
    2*((1/2:ℝ)*C.a)^2*(∫z,‖fittedC C.frame hr hr1 u (x,z)-φ (Ψ u z).1‖^2 ∂Γ)+
    2*(∫z,‖deriv (fun v=>fittedG C.frame hr hr1 v (x,z)) u-(1/2:ℝ) • (meanForce μ F r x-axisForce μ F r x s (φ (Ψ u z).1))‖^2 ∂Γ) at HH
  rw [eΨ u hu] at HH
  rw [hl]
  refine ⟨HH.1,HH.2.trans ?_⟩
  change 2*((1/2:ℝ)*C.a)^2*(∫z,‖DC u z‖^2 ∂Γ)+2*(∫z,‖DH z‖^2 ∂Γ)≤_
  rw [rms_sq Γ _ (Hc u hu).1,rms_sq Γ DH hd.1]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg (Hc u hu).2 _) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hd.2 _) (by norm_num))


set_option maxHeartbeats 800000 in
theorem packed_price (C:Data d) (u:C.ClockChoice) (i:Root C.p) (b:Prefix C.p C.H) (term:Bool) (x:E) (B:ℕ) (hB:B+3≤C.A)
    (T:(E×E)→ℝ→E) (φ:E≃E) (Φ:ℝ→(E×E)→E×E) (e:ℝ) (he:0≤e):
    let r:=radius C.q i.val (List.ofFn b.2)
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
    let s:=endpoint (C.q^2)
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let ε₀:=((2:ℝ)^C.L)⁻¹
    ode C.U C.a r s T→(∀w,φ w=T (x,w) s)→(∀z,Φ 0 z=z)→
    (∀v∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun t=>Φ t z) (vector C.U C.a r s x (1/2) T φ (Φ v z)) v)→
    (∀t∈Icc (0:ℝ) 1,let DC:=fun z:E×E=>fittedC C.frame hr.1 hr.2 t (x,z)-φ (Φ t z).1
       MemLp DC 2 Γ ∧ rms Γ DC≤e)→
    VisitCoefficientLocalZeroResidual.fibre C u i b term x≤ENNReal.ofReal (2*((1/2:ℝ)*C.a)^2*e^2+2*(sqrt (ε₀^B)+e/4)^2) := by
  intro r hr s Γ ε₀ hT hφ h0 hΦ hC
  let t:ℝ:=u i b
  let Rloc:=fun z:E×E=>localResidual C.frame hr.1 hr.2 t (x,z)
  obtain ⟨hLp,hprice⟩:=actual C hr.1 hr.2 x B hB T φ Φ hT hφ h0 hΦ e he hC t (u i b).property
  have hI:Integrable (fun z=>‖Rloc z‖^2) Γ:=hLp.integrable_norm_pow (p:=2) (by norm_num)
  let G:=fun z:E×E=>ENNReal.ofReal (‖Rloc z‖^2)
  have hG:AEMeasurable G Γ:=hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  unfold VisitCoefficientLocalZeroResidual.fibre
  simp_rw [VisitCoefficientLocalZeroResidual.energy_read]
  change (∫⁻w,∫⁻g,G (w,g) ∂stdGaussian E ∂stdGaussian E)≤_
  rw [←lintegral_prod G hG]
  change (∫⁻z,ENNReal.ofReal (‖Rloc z‖^2) ∂Γ)≤_
  rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun _=>sq_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hprice
end
end ColdStartV13.VisitCoefficientGaussianResidualPrice
#print axioms ColdStartV13.VisitCoefficientGaussianResidualPrice.actual

#print axioms ColdStartV13.VisitCoefficientGaussianResidualPrice.packed_price

