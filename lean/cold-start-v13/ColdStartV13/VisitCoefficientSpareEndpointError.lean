import ColdStartV13.VisitGaussianCubeAndFejer
import ColdStartV13.VisitFreshSkewBounds
import ColdStartV13.VisitFreshAutomaticRMS
import ColdStartV13.VisitGaussianZeroMismatch
open Set Filter Finset MeasureTheory
open scoped Topology NNReal ContDiff
open ColdStartV13.GaussianSobolev ColdStartV13.CumulantMajorant
open ColdStartV13.ImplicitRowVolterra ColdStartV13.ImplicitRowGainKernel
open ColdStartV13.ImplicitRowPathOrderTerms ColdStartV13.ImplicitRowKernelExact
open ColdStartV13.ImplicitRowBlockHessian ColdStartV13.ImplicitRowFiniteRecurrence
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.ImplicitRowLeastBudget ColdStartV13.ImplicitRowGainNorm
open ColdStartV13.ImplicitRowTensorSlots ColdStartV13.ImplicitRowTestedSlots
open ColdStartV13.RegSpacePathForces ColdStartV13.SignedAngularActualReadoutPrice
open ColdStartV13.SignedAngularRadiusCancellation ColdStartV13.RegSpaceGainAffineBudget
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalSolution ColdStartV13.V13GainPhysicalRows
open ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularChart ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.GibbsCurvature ColdStartV13.GaussianConvolution ColdStartV13.ForceMixing
open ColdStartV13.GainFieldLipschitz ColdStartV13.GainActualForwardClock ColdStartV13.CurvatureBridge
open ColdStartV13.VisitGaussianSignedRows ColdStartV13.VisitGaussianForceMatrix
open ColdStartV13.VisitGaussianPhysicalInverse ColdStartV13.ClockMatrixInverse ColdStartV13.VisitGaussianInverseSlots
open ColdStartV13.VisitGaussianPhysicalB ColdStartV13.VisitGaussianClockKernel ColdStartV13.VisitGaussianFixedBudget
open ColdStartV13.VisitGaussianFixedCenter ColdStartV13.VisitGaussianPhysicalAxisJets
open ColdStartV13.VisitGaussianCarriedOperator ColdStartV13.VisitGaussianTensorSplits
open ColdStartV13.VisitGaussianNoiseCut ColdStartV13.VisitGaussianClockPowers ColdStartV13.VisitGaussianOperator
open ColdStartV13.VisitGaussianAdmissible ColdStartV13.VisitGaussianOutputPrice ColdStartV13.VisitGaussianCutAction
open ColdStartV13.VisitGaussianClockData ColdStartV13.VisitAllGaussianEnergy ColdStartV13.VisitGaussianMultiplier
open ColdStartV13.ClockFittedAllSlots ColdStartV13.GaussianSobolevGrowth
open ColdStartV13.VisitGaussianClockForce ColdStartV13.VisitGaussianClockOrbit ColdStartV13.VisitGaussianClockLie
open ColdStartV13.VisitGaussianClockIdent ColdStartV13.VisitGaussianClockPairLaw ColdStartV13.SignedAngularProductDiv
open ColdStartV13.GainSkewScalar ColdStartV13.VisitFreshSkewOrbit ColdStartV13.VisitGaussianClockRMS
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.VisitGaussianTerminalStencil
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid
open ColdStartV13.LocalResidualNodes ColdStartV13.VisitController ColdStartV13.VisitClockCancellation

open ColdStartV13.ComparisonTableTree ColdStartV13.VisitGaussianInitialMismatch
open ColdStartV13.VisitGaussianLocalMismatch ColdStartV13.VisitFreshFittedClock
open ColdStartV13.VisitGaussianOrderedCubeTable ColdStartV13.VisitLocalPositionClockEnergy
open ColdStartV13.LocalZeroGainBlock ColdStartV13.QuadratureError
open ProbabilityTheory
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonImpulseGrowth
namespace ColdStartV13.VisitCoefficientSpareEndpointError
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path" => C(UnitInterval,E)
local notation "W" => V (Bool×Fin d)

theorem rms_of_square (μ:Measure (E×E)) (f:E×E→E) (hf:MemLp f 2 μ) :
    VisitGaussianInitialMismatch.rms μ f=Real.sqrt (∫ z,‖f z‖^2 ∂μ) := by
  have hh:=hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
  have hpos:0≤∫z,‖f z‖^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  rw [VisitGaussianInitialMismatch.rms,hh]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,ENNReal.toReal_ofReal (Real.rpow_nonneg hpos _),Real.sqrt_eq_rpow,one_div]

theorem fit_mem {p:ℕ} {q ℓ r:ℝ} (T:Frame p q ℓ E) (hr:0<r) (hr1:r≤1) (x:E) (j:Cube p) :
    MemLp (fun z:E×E=>actualForce T hr hr1 (x,z) j) 2 (γ₂ (Fin d)) := by
  obtain ⟨_,hd⟩:=localRight_lipschitz p q ℓ r (LipschitzWith.const (α:=E×E) x)
      (LipschitzWith.prod_fst (α:=E) (β:=E)) (LipschitzWith.prod_snd (α:=E) (β:=E))
  have hS:=solve_lipschitz _ _ (T.local_force_lip hr hr1) (T.local_row r hr hr1) T.local_contract
  change MemLp _ 2 ((stdGaussian E).prod (stdGaussian E))
  exact VisitFreshAutomaticRMS.of_lip _ _ ((T.local_force_lip hr hr1 j).comp ((pi_eval_lipschitz j).comp (hS.comp hd)))

theorem physical {U:E→ℝ} {κ a r R:ℝ}
    (hk:1≤κ) (ha:0<a) (hr:0<r) (hr1:r≤1) (hU:ContDiff ℝ 1 U)
    (hsc:StrongConvexOn univ κ⁻¹ U) (hLip:∀ x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:E) (hmode:∀ x,U x₀≤U x) (hR:0<R) (hR1:R≤1/2) (hs:0<VisitShift.endpoint R) (hs1:VisitShift.endpoint R<1) (hSmall:a*(r*VisitShift.endpoint R)^2≤1/8)
    (x:E) (ha1:a≤1) (grade:|(1/2:ℝ)| *a*r≤(Real.sqrt (1-(VisitShift.endpoint R)^2)/2)^2)
    (hsm:a*3≤1/8)
    (K A₀ L p B:ℕ) (hK:2≤K) (hA:128≤A₀) (hB:B+3≤A₀) (hL:12≤L) (hKL:L≤K^3)
    (horder:2^p=K^A₀) (hpGrid:1≤p) (hdim:(Fintype.card (Fin d):ℝ)≤(2:ℝ)^L):
    let s:=VisitShift.endpoint R
    let F:=scaledPotential U a
    let μ:=gibbs F
    ∃ Y Q:Cube p→X→Path,
      (∀j y,Y j y=affine r (tAt p R j) (θAt p R L j) y+orderedOp r (tAt p R j) (θAt p R L j) (Q j y)) ∧
      (∀j y u,Q j y u=posteriorForce F (width r (tAt p R j) (θAt p R L j) u) (Y j y u)) ∧
      ∃ S:(E×E)→ℝ→E, ∃ φ:E≃E,
      (∀w,φ w=S (x,w) s) ∧ (∀ y,S y 0=y.2 ∧ ∀ v∈Icc 0 s,HasDerivWithinAt (S y)
        (-r • axisForce μ F r y.1 v (S y v)) (Icc 0 s) v) ∧
      let M:=fun w=>-((fderiv ℝ φ.symm (φ w)).comp (fderiv ℝ (fun y=>S (y,w) s) x))
      let V:=fun y:E×E=>(1/2:ℝ) • (M y.1 y.2,meanForce μ F r x-axisForce μ F r x s (φ y.1))
      ∃ Ψ:ℝ→(E×E)→E×E,(∀ z,Ψ 0 z=z) ∧
        ∀u∈Icc (0:ℝ) 1,MeasurePreserving (Ψ u) (γ₂ (Fin d)) (γ₂ (Fin d)) ∧ (∀ z,HasDerivAt (fun t=>Ψ t z) (V (Ψ u z)) u) ∧
        let G:=fun v (z:E×E)=>meanForce μ F r x-axisForce μ F r x s (φ (Ψ v z).1)
        let ε₀:=((2:ℝ)^L)⁻¹
        ∀ (q ℓ:ℝ) (T:Frame p q ℓ E),
          let Uδ:=fun (i:Clock p) (z:E×E)=>actualForce T hr hr1 (x,z) (startIndex i)-actualForce T hr hr1 (x,z) (outIndex i)-G (node ((2^p)^2) i) z
          let dD:=fun z=>deriv (fun v=>clock true true T hr hr1 x v z) u-(1/2:ℝ) • G u z
          MemLp dD 2 (γ₂ (Fin d)) ∧ VisitGaussianInitialMismatch.rms (γ₂ (Fin d)) dD≤Real.sqrt (ε₀^B)+
              ∑i:Clock p,|(1/2:ℝ)*value ((2^p)^2) u i| * VisitGaussianInitialMismatch.rms (γ₂ (Fin d)) (Uδ i) := by
  intro s F μ
  obtain ⟨Y,Q,hY,hQ,S,φ,hφ,hS,Ψ,h0,H⟩:=VisitGaussianOrderedCubeTable.scheduled hk ha hr hr1 hU hsc hLip x₀ hmode hR hR1 hs hs1 hSmall x (1/2) ha1 grade hsm K A₀ L p B hK hA hB hL hKL horder hpGrid hdim
  refine ⟨Y,Q,hY,hQ,S,φ,hφ,hS,Ψ,h0,?_⟩
  intro u hu
  obtain ⟨hpres,hv,_,hE⟩:=H u hu
  refine ⟨hpres,hv,?_⟩
  intro G ε₀ q ℓ T Uδ dD
  let Γ:=γ₂ (Fin d)
  let : IsProbabilityMeasure Γ := by change IsProbabilityMeasure ((stdGaussian E).prod (stdGaussian E));infer_instance
  let c:=fun j=>(1/2:ℝ)*gRate p u j
  let e:=fun z:E×E=>(∑j,c j • table Q r x Ψ j z)-(1/2:ℝ) • G u z
  have hQr:= (VisitFreshSkewBounds.native hk ha hr hr1 hU hsc hLip x₀ hmode hs hs1 S hS x φ hφ).2.2
  have hM:=VisitFreshAutomaticRMS.of_lip (stdGaussian E) _ hQr
  have hMF:MemLp (fun z:E×E=>axisForce μ F r x s (φ z.1)) 2 Γ :=
    hM.comp_measurePreserving (measurePreserving_fst (μ:=stdGaussian E) (ν:=stdGaussian E))
  have hG (v:ℝ) (hv:v∈Icc (0:ℝ) 1) : MemLp (G v) 2 Γ :=
    ((memLp_const (meanForce μ F r x)).sub hMF).comp_measurePreserving (H v hv).1
  have hsd:s^2<1:=by nlinarith only [mul_self_lt_mul_self hs.le hs1]
  have hEnds:=VisitGaussianOrderedCubeTable.ends hpGrid hk ha hr hr1 hU hsc hLip x₀ hmode hs.le hsd x Y Q hY hQ S φ hφ hS Ψ
  let k:=fun i:Clock p=> (1/2:ℝ)*value ((2^p)^2) u i
  have heq (z:E×E) : e z=(∑i:Clock p,k i • G (node ((2^p)^2) i) z)-(1/2:ℝ) • G u z := by
    have h:=VisitGaussianTerminalStencil.g_row hpGrid u (fun j=>table Q r x Ψ j z)
    simp_rw [hEnds] at h
    change (∑ j,((1/2:ℝ)*gRate p u j) • table Q r x Ψ j z)-_=_
    rw [show (∑ j,((1/2:ℝ)*gRate p u j) • table Q r x Ψ j z)=
      (1/2:ℝ) • ∑ j,gRate p u j • table Q r x Ψ j z by simp [smul_sum,smul_smul],h,smul_sum]
    simp only [k,smul_smul,G,F,μ,s]
  have me:MemLp e 2 Γ := by
    rw [funext heq]
    have mj (j:Clock p):MemLp (fun z=>k j • G (node ((2^p)^2) j) z) 2 Γ := (hG _ (node_mem_unitInterval _ (j:ℕ))).const_smul (k j)
    exact (memLp_finsetSum (Finset.univ:Finset (Clock p)) (fun j _=>mj j)).sub ((hG u hu).const_smul (1/2:ℝ))
  have hprice:VisitGaussianInitialMismatch.rms Γ e ≤ Real.sqrt (ε₀^B) := (rms_of_square Γ e me).trans_le (Real.sqrt_le_sqrt hE)
  have mU i : MemLp (Uδ i) 2 Γ := ((fit_mem T hr hr1 x (startIndex i)).sub (fit_mem T hr hr1 x (outIndex i))).sub (hG _ (node_mem_unitInterval _ i))
  have hd:(∀z,dD z=e z+∑i:Clock p,k i • Uδ i z) := by
    intro z
    change deriv (fun v=>fittedG T hr hr1 v (x,z)) u-(1/2:ℝ) • G u z=_
    rw [(fittedG_hasDerivAt T hr hr1 u (x,z)).deriv,VisitGaussianTerminalStencil.g_row hpGrid u,heq]
    simp only [k,Uδ,smul_sum,smul_smul,smul_sub,sum_sub_distrib]
    abel
  have md:=mem_linear Γ k Uδ e dD mU me hd
  exact ⟨md,(linear_error Γ k Uδ mU e dD me md hd).trans (add_le_add_left hprice _)⟩
end
end ColdStartV13.VisitCoefficientSpareEndpointError
#print axioms ColdStartV13.VisitCoefficientSpareEndpointError.physical

