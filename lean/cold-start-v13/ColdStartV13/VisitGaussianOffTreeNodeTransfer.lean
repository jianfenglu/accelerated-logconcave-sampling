import ColdStartV13.VisitGaussianOffTreeSolve
import ColdStartV13.VisitGaussianOffTreeRawStencils

namespace ColdStartV13.VisitGaussianOffTreeNodeTransfer
open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.Quadrature ColdStartV13.QuadratureTensor
open ColdStartV13.VisitCoefficients ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.GainAngleRead ColdStartV13.SignedAngularSource
open ColdStartV13.SignedAngularVelocityGaussian ColdStartV13.QuadratureError
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.V13OrderedGainGeometry ColdStartV13.ImplicitRowVolterra
open ColdStartV13.VisitGaussianOrderedCubeTable ColdStartV13.RegSpaceForceIdentity
open ColdStartV13.VisitCoefficientCubeRegularity
open ColdStartV13.VisitGaussianOffTreeSolve ColdStartV13.VisitGaussianOffTreeRawStencils
open ColdStartV13.VisitGaussianOffTreeOrbit
open ColdStartV13.VisitCoefficientDerivativeFixture (force)
open ColdStartV13.VisitGaussianInitialMismatch (rms)
open private ColdStartV13.VisitGaussianScalarEndpoints.force_actual from ColdStartV13.VisitGaussianScalarEndpoints
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path" => C(UnitInterval,E)
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

set_option maxHeartbeats 900000 in
theorem actual (C:Data d) {r R δ:ℝ} (h:Valid C r R δ)
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z)
    (HG:Genuine C r R δ A φ Ψ) (x:E) (e:ℝ) (he:0≤e)
    (HW:∀u∈unit,∀v∈unit,∀c∈unit,MemLp (W C r R δ x A (Ψ x) u v c) 2 Γ ∧
      rms Γ (W C r R δ x A (Ψ x) u v c)≤e)
    (HGs:∀u∈unit,∀c∈unit,MemLp (G C r R δ x A (Ψ x) u c) 2 Γ ∧
      rms Γ (G C r R δ x A (Ψ x) u c)≤e):
    ∃ Y Q:Cube C.p→X→Path,
      (∀j y,Y j y=affine r (tAt C.p R j) (θAt C.p R C.L j) y+
        orderedOp r (tAt C.p R j) (θAt C.p R C.L j) (Q j y)) ∧
      (∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
        (width r (tAt C.p R j) (θAt C.p R C.L j) u) (Y j y u)) ∧
      ∀j,
        let DC:=fun z=>fit C h x z j-table Y r x (Ψ x) j z
        let DQ:=fun z=>forceFit C h x z j-sampled C r R x A (Ψ x) j z
        (MemLp DC 2 Γ ∧ rms Γ DC≤4*e) ∧ (MemLp DQ 2 Γ ∧ rms Γ DQ≤4*e):=by
  have hr:=radius_pos C h
  have hR:=ratio_pos C h
  have h90:90≤C.A:=by have:=C.hA;omega
  obtain ⟨_,hq,hq2,_,_,_,_⟩:=ColdStartV13.ComparisonTableBounds.scheduled_row_inputs h90 C.k16 rfl C.cut
  have hq1:C.q≤1:=hq2.trans (by norm_num)
  have ha:C.a≤C.q^5:=pow_le_pow_of_le_one hq.le hq1 (by omega)
  have ha32:C.a≤(1/2:ℝ)^5:=ha.trans (pow_le_pow_left₀ hq.le hq2 _)
  have hsm:C.a*3≤1/8:=by norm_num at ha32 ⊢;linarith
  have hL:32≤C.L:=by
    change 32≤C.k^2*C.p
    have h:=Nat.mul_le_mul (Nat.pow_le_pow_left C.k16 2) C.p1
    omega
  let u:=fun j:Cube C.p=>node ((2^C.p)^2) j.1
  let v:=fun j:Cube C.p=>node (2^C.p) j.2.1
  let c:=fun j:Cube C.p=>node (2^C.p) j.2.2
  have hu(j:Cube C.p):u j∈unit:=node_mem_unitInterval _ _
  have hv(j:Cube C.p):v j∈unit:=node_mem_unitInterval _ _
  have hc(j:Cube C.p):c j∈unit:=node_mem_unitInterval _ _
  obtain ⟨hs,hs1,_,heps,hGeo⟩:=VisitGaussianPhysicalCubeGeometry.actual C.p C.L hR h.ratio_hi hL
  have gd(j:Cube C.p):=hGeo (v j) (hv j) (c j) (hc j)
  have hd(j:Cube C.p):(tAt C.p R j)^2+(θAt C.p R C.L j)^2<1:=(gd j).2.2.2.2.2.1
  have H(j:Cube C.p):=VisitGaussianOrderedCubeTable.solve C.hk C.pars.1 hr h.radius_hi
    hsm C.hU C.hsc C.hlip C.x₀ C.hmode (hd j)
  choose Y Q hY hQ using H
  refine ⟨Y,Q,hY,hQ,?_⟩
  let P:=table Y r x (Ψ x)
  let S:=sampled C r R x A (Ψ x)
  have hEnd(j:Cube C.p)(z:Z):
      let y:=Ψ x (u j) z
      P j z=x+(r*tAt C.p R j) • orderedRead A r x y.1 y.2 (tAt C.p R j) (θAt C.p R C.L j)+
        (r*θAt C.p R C.L j) • A (θAt C.p R C.L j) 0 x y.2 ∧ table Q r x (Ψ x) j z=S j z:=by
    intro y
    let b:=packed (r⁻¹ • x) y.1 y.2
    have hg:=gd j
    apply VisitGaussianInteriorTrueForce.center C.hk C.pars.1 hr h.radius_hi
      hg.1.1 hg.2.1.2 hg.2.2.2.2.1 C.hU C.hsc C.hlip C.x₀ C.hmode (hd j)
      x y.1 y.2 A HG.1 _ (Y j b) (Q j b) (hY j b) (hQ j b)
    intro a ha θ' hθ f w
    have hθe:|θ'|≤(1-endpoint R)/16:=by
      rcases hθ with ho|ho
      · rw [ho,abs_zero];exact heps.le
      · rw [ho];exact hg.2.2.2.1
    exact HG.2.1 a ha θ' hθe f w
  have hForce(j:Cube C.p)(z:Z):nodeForce C r R j (P j z)=S j z:=by
    let y:=Ψ x (u j) z
    let b:=packed (r⁻¹ • x) y.1 y.2
    have hF:=ColdStartV13.VisitGaussianScalarEndpoints.force_actual
      C.hk C.pars.1 hr h.radius_hi C.hU C.hsc C.hlip C.x₀ C.hmode (hd j)
      (Y j b) (Q j b) (hQ j b) ⟨1,by norm_num⟩
    change C.frame.force (r*radial (tAt C.p R j) (θAt C.p R C.L j))
      (Y j b ⟨1,by norm_num⟩)=S j z
    rw [VisitCoefficientPhysicalCube.native_force]
    rw [VisitCoefficientPhysicalCube.width_endpoint] at hF
    exact hF.symm.trans (hEnd j z).2
  have hYP(j:Cube C.p):MemLp (P j) 2 Γ ∧ MemLp (fun z=>nodeForce C r R j (P j z)) 2 Γ:=by
    obtain ⟨K,hy,hq⟩:=smooth_lip C.hk C.pars.1 hr h.radius_hi hsm C.hU C.hsc C.hlip C.x₀ C.hmode
      (hd j) (Y j) (Q j) (hY j) (hQ j)
    have hm:=((HG.2.2.2 x).2 (u j) (hu j)).1
    have heq:(fun z=>nodeForce C r R j (P j z))=table Q r x (Ψ x) j:=
      funext fun z=>(hForce j z).trans (hEnd j z).2.symm
    rw [heq]
    exact ⟨endpoint_mem (r⁻¹ • x) _ hm _ hy,endpoint_mem (r⁻¹ • x) _ hm _ hq⟩
  let Err:=fun (j:Cube C.p) z=>rhs C r R x z j+
     (∑k,coefficient C.p r δ R C.L j k • nodeForce C r R k (P k z))-P j z
  have heq(j:Cube C.p)(z:Z):Err j z=
      (r*tAt C.p R j) • W C r R δ x A (Ψ x) (u j) (v j) (c j) z+
      (r*θAt C.p R C.L j) • G C r R δ x A (Ψ x) (u j) (c j) z:=by
    dsimp only [Err]
    simp_rw [hForce]
    have matrix_split: (∑k,coefficient C.p r δ R C.L j k • S k z)=
        (r*tAt C.p R j) • (∑k,thetaW C.p r δ R C.L (u j) (v j) (c j) k • S k z)+
        (r*θAt C.p R C.L j) • (∑k,thetaG C.p r δ R C.L (u j) (c j) k • S k z):=by
      simp only [coefficient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,Finset.smul_sum,
        smul_smul,Finset.sum_add_distrib,u,v,c]
    rw [matrix_split,(hEnd j z).1]
    simp only [rhs,W,G,S,smul_sub,smul_add,tAt,θAt,v,c]
    abel
  have hResid(j:Cube C.p):MemLp (Err j) 2 Γ ∧ rms Γ (Err j)≤2*e:=by
    let a:=r*tAt C.p R j
    let b:=r*θAt C.p R C.L j
    let WX:=W C r R δ x A (Ψ x) (u j) (v j) (c j)
    let Z₀:=G C r R δ x A (Ψ x) (u j) (c j)
    have hX:=HW (u j) (hu j) (v j) (hv j) (c j) (hc j)
    have hZ:=HGs (u j) (hu j) (c j) (hc j)
    rw [show Err j=a • WX+b • Z₀ from funext (heq j)]
    refine ⟨(hX.1.const_smul _).add (hZ.1.const_smul _),?_⟩
    have hA:|a|≤1:=by
      have ht:0≤tAt C.p R j:=(gd j).1.1
      rw [abs_mul,abs_of_pos hr,abs_of_nonneg ht]
      exact (mul_le_of_le_one_right hr.le ((gd j).1.2.trans (endpoint_le_one R))).trans h.radius_hi
    have hB:|b|≤1:=by
      rw [abs_mul,abs_of_pos hr]
      have hh:|θAt C.p R C.L j|≤1:=by
        have ha:|θAt C.p R C.L j|≤(1-endpoint R)/16:=(gd j).2.2.2.1
        linarith only [ha,hs]
      exact (mul_le_of_le_one_right hr.le hh).trans h.radius_hi
    have H:=lpNorm_add_le (g:=b • Z₀) (hX.1.const_smul a) (by norm_num)
    rw [lpNorm_const_smul,lpNorm_const_smul] at H
    change rms Γ (a • WX+b • Z₀)≤|a| *rms Γ WX+|b| *rms Γ Z₀ at H
    exact H.trans ((add_le_add
      ((mul_le_of_le_one_left ENNReal.toReal_nonneg hA).trans hX.2)
      ((mul_le_of_le_one_left ENNReal.toReal_nonneg hB).trans hZ.2)).trans_eq (by ring))
  have Hp:=stable C h x P (fun j=>(hYP j).1) (fun j=>(hYP j).2) (2*e) (by positivity) hResid
  have hC: C.a*(bound C h:ℝ)≤1/4:=(budget C h).2
  have hden:0<1-C.a*(bound C h:ℝ):=by linarith only [hC]
  have hb:2*e/(1-C.a*(bound C h:ℝ))≤4*e:=by
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_right hC he,he]
  have hf:C.a*(2*e/(1-C.a*(bound C h:ℝ)))≤4*e:=
    (mul_le_of_le_one_left (div_nonneg (by positivity) hden.le) C.pars.2.1).trans hb
  intro j DC DQ
  have J:=Hp j
  have eq:(fun z=>forceFit C h x z j-nodeForce C r R j (P j z))=DQ:=
    funext (fun z=>congrArg (fun v=>forceFit C h x z j-v) (hForce j z))
  have HD:=J.2
  change MemLp (fun z=>forceFit C h x z j-nodeForce C r R j (P j z)) 2 Γ ∧
    rms Γ (fun z=>forceFit C h x z j-nodeForce C r R j (P j z))≤_ at HD
  rw [eq] at HD
  exact ⟨⟨J.1.1,J.1.2.trans hb⟩,⟨HD.1,HD.2.trans hf⟩⟩
end
end ColdStartV13.VisitGaussianOffTreeNodeTransfer

#print axioms ColdStartV13.VisitGaussianOffTreeNodeTransfer.actual
