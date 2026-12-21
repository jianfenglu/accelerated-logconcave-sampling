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
namespace ColdStartV13.VisitCoefficientLocalGPrecision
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
open scoped ContDiff NNReal
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "X"=>ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path"=>C(UnitInterval,E)


theorem dimension (C:Data d):(d:ℝ)≤(2:ℝ)^C.L := by
  have hsize:(d:ℝ)≤Precision.size d C.eps:=(le_max_left _ _).trans (le_max_left _ _)
  have hW:Precision.size d C.eps≤(C.k:ℝ)^(C.k^2):=(Precision.selected_fit C.A (Precision.size d C.eps)).2
  have hk:(C.k:ℝ)=(2:ℝ)^C.s:=by simp [Data.k]
  have hA:1≤C.A:=by have:=C.hA;omega
  have hs:C.s≤C.s*C.A:=Nat.le_mul_of_pos_right _ hA
  refine (hsize.trans hW).trans ?_
  nth_rewrite 1 [hk]
  rw [←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  change C.s*C.k^2≤C.k^2*(C.s*C.A)
  rw [Nat.mul_comm C.s (C.k^2)];exact Nat.mul_le_mul_left _ hs

theorem clock_budget (C:Data d) {r:ℝ} (hr:0≤r) (hr1:r≤1) {e:ℝ} (he:0≤e) (g:Clock C.p→ℝ)
    (hge:∀i,0≤g i) (hG:∀i,g i≤e):
    (C.a*(r*endpoint (C.q^2)))*(∑i,g i)≤e/4 := by
  have hs:0≤endpoint (C.q^2):=sqrt_nonneg _
  have hs1:=endpoint_le_one (C.q^2)
  have hrs:0≤r*endpoint (C.q^2):=mul_nonneg hr hs
  have hrs1:r*endpoint (C.q^2)≤1:=(mul_le_of_le_one_right hr hs1).trans hr1
  have hcard:Fintype.card (Clock C.p)≤Fintype.card (Cube C.p):=by
    simp only [Clock,Cube,Axis,Fintype.card_prod,Fintype.card_fin]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hq:0<C.q:=C.frame.q_pos
  have hqm:C.q≤1:=by obtain ⟨_,_,hh,_⟩:=scheduled_row_inputs (show 90≤C.A by have:=C.hA;omega) C.k16 rfl C.cut;exact hh.trans (by norm_num)
  have hentry:1≤112/C.q^4:=((le_div_iff₀ (by positivity)).2 (by nlinarith only [pow_le_one₀ hq.le hqm (n:=4)]))
  have hR:(Fintype.card (Clock C.p):ℝ)≤rowBound C.p C.q:=by
    exact (Nat.cast_le.mpr hcard).trans (by unfold rowBound;exact le_mul_of_one_le_right (by positivity) hentry)
  have hn:∑i,g i≤(Fintype.card (Clock C.p):ℝ)*e:=(Finset.sum_le_sum (fun j _=>hG j)).trans_eq (by simp)
  calc _≤C.a*((Fintype.card (Clock C.p):ℝ)*e):=mul_le_mul (mul_le_of_le_one_right C.pars.1.le hrs1) hn (Finset.sum_nonneg (fun i _=>hge i)) C.pars.1.le
       _=(C.a*(Fintype.card (Clock C.p):ℝ))*e:=by ring
       _≤(1/4:ℝ)*e:=mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hR C.pars.1.le).trans (frame_price C).2.2) he
       _=e/4:=by ring

theorem universal (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (B:ℕ) (hB:B+3≤C.A)
    (T:(E×E)→ℝ→E) (φ:E≃E) (Φ:ℝ→(E×E)→E×E)
    (hT:ode C.U C.a r (endpoint (C.q^2)) T) (hφ:∀w,φ w=T (x,w) (endpoint (C.q^2)))
    (h0':∀z,Φ 0 z=z)
    (hΦ:∀v∈Icc (0:ℝ) 1,∀z,HasDerivAt (fun t=>Φ t z)
      (vector C.U C.a r (endpoint (C.q^2)) x (1/2) T φ (Φ v z)) v)
    (e:ℝ) (he:0≤e):
    let R:=C.q^2
    let s:=endpoint R
    let F:=scaledPotential C.U C.a
    let μ:=gibbs F
    let Γ:=(stdGaussian E).prod (stdGaussian E)
    let ε₀:=((2:ℝ)^C.L)⁻¹
    (∀i:Clock C.p,let t:=node ((2^C.p)^2) i
        rms Γ (fun z:E×E=>fittedC C.frame hr hr1 t (x,z)-φ (Φ t z).1)≤e)→
    ∀u∈Icc (0:ℝ) 1,
      let D:=fun z:E×E=>deriv (fun v=>fittedG C.frame hr hr1 v (x,z)) u-
          (1/2:ℝ) • (meanForce μ F r x-axisForce μ F r x s (φ (Φ u z).1))
      let P:=fun z:E×E=>fittedG C.frame hr hr1 u (x,z)-(Φ u z).2
      let K:=Real.sqrt (ε₀^B)+e/4
      (MemLp D 2 Γ ∧ rms Γ D≤K) ∧ MemLp P 2 Γ ∧ rms Γ P≤u*K := by
  intro R s F μ Γ ε₀ hp u hu D P K
  have hR:0<R:=sq_pos_of_pos C.frame.q_pos
  have hg:=C.frame.q_ceil
  have ht:0<1-R^2:=by nlinarith only [mul_self_le_mul_self hR.le hg]
  have hs:0<s:=sqrt_pos.mpr ht
  have hs1:s<1:=by nlinarith only [show s^2=1-R^2 from Real.sq_sqrt ht.le,sq_pos_of_pos hR,hs]
  obtain ⟨_,_,_,_,S,ψ,hψ,hS,Ψ,h0,H⟩:=VisitCoefficientScheduledVertical.actual C hr hr1 x B hB (dimension C)
  obtain ⟨eφ,eΨ⟩:=physical_unique C.hk C.pars.1 hr hr1 C.hU C.hsc C.hlip C.x₀ C.hmode hs hs1 x (1/2) S T ψ φ Ψ Φ hS hψ hT hφ h0 h0' (fun v hv z=>(H v hv).2.1 z) hΦ
  subst ψ
  let n:=fun i:Clock C.p=>node ((2^C.p)^2) i
  let g:=fun i:Clock C.p=>rms Γ (fun z:E×E=>fittedC C.frame hr hr1 (n i) (x,z)-φ (Ψ (n i) z).1)
  have gh(i):g i≤e:=by
    dsimp only [g]
    rw [eΨ _ (node_mem_unitInterval ((2^C.p)^2) i.val)];exact hp i
  let D₀:=fun z:E×E=>deriv (fun v=>fittedG C.frame hr hr1 v (x,z)) u-
    (1/2:ℝ) • (meanForce μ F r x-axisForce μ F r x s (φ (Ψ u z).1))
  let P₀:=fun z:E×E=>fittedG C.frame hr hr1 u (x,z)-(Ψ u z).2
  have eD:D₀=D:=by dsimp only [D₀,D];rw [eΨ u hu]
  have eP:P₀=P:=by dsimp only [P₀,P];rw [eΨ u hu]
  have bgt:(C.a*(r*s))*(∑i,g i)≤e/4:=clock_budget C hr.le hr1 he g (fun _=>ENNReal.toReal_nonneg) gh
  have HH:=(H u hu).2.2
  change (MemLp D₀ 2 Γ ∧ rms Γ D₀≤sqrt (ε₀^B)+(C.a*(r*s))*(∑i,g i)) ∧ MemLp P₀ 2 Γ ∧ rms Γ P₀≤u*(sqrt (ε₀^B)+(C.a*(r*s))*(∑i,g i)) at HH
  rw [eD,eP] at HH
  exact ⟨⟨HH.1.1,HH.1.2.trans (add_le_add_right bgt _)⟩,HH.2.1,HH.2.2.trans (mul_le_mul_of_nonneg_left (add_le_add_right bgt _) hu.1)⟩

end
end ColdStartV13.VisitCoefficientLocalGPrecision
#print axioms ColdStartV13.VisitCoefficientLocalGPrecision.clock_budget
#print axioms ColdStartV13.VisitCoefficientLocalGPrecision.universal

