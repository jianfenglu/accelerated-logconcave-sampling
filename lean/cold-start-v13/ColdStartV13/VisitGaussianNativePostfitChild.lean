import ColdStartV13.VisitGaussianNativeCubePrice
import ColdStartV13.VisitGaussianNativeLocalCenterTransfer
import ColdStartV13.VisitCoefficientActualEightPortWiring
import ColdStartV13.VisitCoefficientAnalyticAbsorption
import ColdStartV13.VisitCoefficientGaussianNodeTransfer

open Set Finset MeasureTheory ProbabilityTheory
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitGrid ColdStartV13.QuadratureTensor ColdStartV13.GainAngleFlow
open ColdStartV13.Quadrature ColdStartV13.QuadratureError ColdStartV13.ComparisonTableTree
open ColdStartV13.V13GainPhysicalRows ColdStartV13.V13GainPhysicalSolution
open ColdStartV13.SignedAngularSource ColdStartV13.VisitGaussianOrderedCubeTable
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.ClockScheduledHstarPrice
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.VisitShift
open ColdStartV13.VisitCoefficientPhysicalDyadic ColdStartV13.VisitCoefficientLocalCPrecision
open ColdStartV13.VisitCoefficientActualEightPortWiring ColdStartV13.VisitCoefficientDerivativeFixture
open ColdStartV13.VisitCoefficientPhysicalCube ColdStartV13.VisitCoefficientInteriorNodeCancel
open ColdStartV13.LocalZeroGainBlock ColdStartV13.VisitGaussianLocalMismatch
open ColdStartV13.VisitGaussianInitialMismatch (rms)
namespace ColdStartV13.VisitGaussianNativePostfitChild
noncomputable section
variable {d:ℕ}
local notation "E" => V (Fin d)
local notation "Z" => E×E
local notation "X" => ColdStartV13.V13GainPhysicalRows.GainInput (J:=Bool) (ι:=Fin d)
local notation "Path" => C(UnitInterval,E)
local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)

/-- The complete two-port discrepancy inserts the exact original center
and force rows, prior to re-solving the table. The rowwise L² budget has
no factor for the number of child nodes. -/
theorem inserted (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E)
    (Y Q:Cube C.p→X→Path)
    (hY:∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
      orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y))
    (hQ:∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
      (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u))
    (A:ℝ→ℝ→E→E→E) (φ:E→E≃E) (Ψ:E→ℝ→Z→Z) (HG:SmoothGenuine C r A φ Ψ)
    (e:ℝ)
    (W:∀u∈unit,∀v∈unit,∀c∈unit,
      MemLp (werr C r x (Ψ x) A u v c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A u v c)≤e)
    (G:∀j,MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ rms Γ (gerr C r x (Ψ x) A j)≤e):
    ∀j,let D:=nodeError (r:=r) C.frame x (table Y r x (Ψ x)) j
      MemLp D 2 Γ ∧ rms Γ D≤2*e:=by
  intro j D
  let t:=tAt C.p (C.q^2) j
  let θ:=θAt C.p (C.q^2) C.L j
  let W₀:=werr C r x (Ψ x) A (node ((2^C.p)^2) j.1) (node (2^C.p) j.2.1) (node (2^C.p) j.2.2)
  let G₀:=gerr C r x (Ψ x) A j
  have hW:MemLp W₀ 2 Γ ∧ rms Γ W₀≤e:=
    W _ (node_mem_unitInterval _ _) _ (node_mem_unitInterval _ _) _ (node_mem_unitInterval _ _)
  have hG:MemLp G₀ 2 Γ ∧ rms Γ G₀≤e:=G j
  have eq:D=(r*t) • W₀+(r*θ) • G₀:=
    funext (fun z=>(grid C hr hr1 x Y Q hY hQ (Ψ x) A HG.1.1 HG.1.2.1 j z).2)
  rw [eq]
  refine ⟨(hW.1.const_smul _).add (hG.1.const_smul _),?_⟩
  have m:=lpNorm_add_le (g:=(r*θ) • G₀) (hW.1.const_smul (r*t)) (by norm_num)
  rw [lpNorm_const_smul,lpNorm_const_smul] at m
  change rms Γ ((r*t) • W₀+(r*θ) • G₀)≤|r*t| * rms Γ W₀+|r*θ| * rms Γ G₀ at m
  have geom:=geometry (sq_pos_of_pos C.frame.q_pos) C.frame.q_ceil C.frame.L_floor j
  have ht:t≤1:=geom.time_hi.trans (endpoint_le_one _)
  have hw:|r*t|≤1:=by
    rw [abs_mul,abs_of_pos hr,abs_of_nonneg geom.time_lo]
    exact (mul_le_of_le_one_right hr.le ht).trans hr1
  have ha:|θ|≤1:=by
    have h:|θ|≤(1-endpoint (C.q^2))/16:=(angle_tube C j).2.2.2.1
    have hs:0≤endpoint (C.q^2):=Real.sqrt_nonneg _
    linarith only [h,hs]
  have hg:|r*θ|≤1:=by
    rw [abs_mul,abs_of_pos hr]
    exact (mul_le_of_le_one_right hr.le ha).trans hr1
  exact m.trans ((add_le_add
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hw).trans hW.2)
    ((mul_le_of_le_one_left ENNReal.toReal_nonneg hg).trans hG.2)).trans_eq (by ring))

/-- Manuscript Lemma fresh, all local original nodal residuals, solved
centers and forces, simultaneously at every allowed path prefix. The actual
postfit comparison is between the literal native solve and the exact
ordered source starting on the same actual stationary orbit. -/
theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{dim:ℕ}(C:Data dim),Amin≤C.A→∀(i:Root C.p)(b:Prefix C.p C.H),
      let r:=radius C.q i.val (List.ofFn b.2)
      let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn b.2)
      let ε:=(base C)⁻¹
      let γ:=Measure.prod (stdGaussian (V (Fin dim))) (stdGaussian (V (Fin dim)))
      ∃ A φ Ψ,SmoothGenuine C r A φ Ψ ∧ ∀x:V (Fin dim),
        ∃Y Q:Cube C.p→GainInput (J:=Bool) (ι:=Fin dim)→C(UnitInterval,V (Fin dim)),
        (∀j y,Y j y=affine r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) y+
          orderedOp r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) (Q j y)) ∧
        (∀j y u,Q j y u=posteriorForce (scaledPotential C.U C.a)
          (width r (tAt C.p (C.q^2) j) (θAt C.p (C.q^2) C.L j) u) (Y j y u)) ∧
        ∀j:Cube C.p,
          let P:=table Y r x (Ψ x)
          let D:=nodeError (r:=r) C.frame x P j
          let DC:=fun z:V (Fin dim)×V (Fin dim)=>C.frame.localSolve r hr.1 hr.2 x z.1 z.2 j-P j z
          let DQ:=fun z:V (Fin dim)×V (Fin dim)=>actualForce C.frame hr.1 hr.2 (x,z) j-table Q r x (Ψ x) j z
          (MemLp D 2 γ ∧ rms γ D≤ε^target) ∧
          (MemLp DC 2 γ ∧ rms γ DC≤ε^target) ∧
          (MemLp DQ 2 γ ∧ rms γ DQ≤ε^target):=by
  let B:=target+2
  refine ⟨max 8040 (2*(2*(B+8)+3)+1),?_⟩
  intro dim C hA i b r hr ε γ
  have hA₀:8040≤C.A:=(le_max_left _ _).trans hA
  have hAB:2*(2*(B+8)+3)+1≤C.A:=(le_max_right _ _).trans hA
  obtain ⟨hD,hDim,_,_,_,_⟩:=list_budget C i b
  have hε:0≤ε:=inv_nonneg.mpr ((by norm_num: (0:ℝ)≤2).trans hD)
  have hε2:ε≤1/2:=by
    rw [one_div]
    exact (inv_le_inv₀ (lt_of_lt_of_le (by norm_num) hD) (by norm_num)).2 hD
  let η:=ε^(B+8)
  let e:=ε^B
  have hη:0≤η:=pow_nonneg hε _
  have he:0≤e:=pow_nonneg hε _
  have hrate:4*e≤ε^target:=by
    dsimp only [e,B]
    rw [pow_add,←mul_assoc]
    calc _≤(4*ε^target)*(1/2:ℝ)^2:=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε hε2 2) (by positivity)
         _=_:=by ring
  obtain ⟨A,φ,Ψ,HG⟩:=VisitCoefficientActualEightPortWiring.physical C hr.1 hr.2
  refine ⟨A,φ,Ψ,HG,?_⟩
  intro x
  obtain ⟨Y,Q,hY,hQ,_⟩:=VisitCoefficientGaussianNodeTransfer.native C hr.1 hr.2 x
  refine ⟨Y,Q,hY,hQ,?_⟩
  have Hcube:CubeBound C r A (Ψ x) x η:=
    VisitGaussianNativeCubePrice.actual C B hA₀ hAB hDim hr.1 hr.2 A φ Ψ HG.1 HG.2.1 x
  have Hvalue:=VisitCoefficientScheduledValuePrice.price C hr.1 A φ Ψ HG.1 HG.2.1
    HG.2.2.2.1 HG.2.2.1 HG.2.2.2.2 x hη hη Hcube.1 Hcube.2.1
  have Habs:=VisitCoefficientAnalyticAbsorption.actual C i b B η η hη hη le_rfl le_rfl
  let ψ:=(C.q^2)^2/(C.L:ℝ)
  have hW:∀u∈unit,∀v∈unit,∀c∈unit,
      MemLp (werr C r x (Ψ x) A u v c) 2 γ ∧ rms γ (werr C r x (Ψ x) A u v c)≤e:=by
    intro u hu v hv c hc
    have H:=(Hvalue u hu v hv c hc).1
    exact ⟨H.1,H.2.trans (by simpa only [mul_assoc,VisitCoefficientDerivativeFixture.R] using Habs.1)⟩
  have hG:∀j,MemLp (gerr C r x (Ψ x) A j) 2 γ ∧ rms γ (gerr C r x (Ψ x) A j)≤e:=by
    intro j
    have h0:(0:ℝ)∈unit:=by norm_num [unit]
    rw [VisitCoefficientNativeValueRows.gerr_eq]
    have H:=(Hvalue (node ((2^C.p)^2) j.1) (node_mem_unitInterval ((2^C.p)^2) j.1)
      0 h0 (node (2^C.p) j.2.2) (node_mem_unitInterval (2^C.p) j.2.2)).2
    refine ⟨H.1,H.2.trans ?_⟩
    calc (1/2:ℝ)*(2*η)+(2*r*ψ)*η=2*((1/2:ℝ)+r*ψ)*η:=by ring
         _≤e:=Habs.2.1
  have hres:=inserted C hr.1 hr.2 x Y Q hY hQ A φ Ψ HG e hW hG
  have h90:90≤C.A:=by omega
  obtain ⟨_,hq,hq1,_⟩:=ColdStartV13.ComparisonTableBounds.scheduled_row_inputs h90 C.k16 rfl C.cut
  have hsm:C.a*3≤1/8:=by
    have hq' : C.a≤C.q^5:=pow_le_pow_of_le_one hq.le (hq1.trans (by norm_num)) (by omega)
    have hh:C.a≤(1/2:ℝ)^5:=hq'.trans (pow_le_pow_left₀ hq.le hq1 _)
    norm_num at hh
    linarith
  have hpres:∀u∈unit,MeasurePreserving (Ψ x u) γ γ:=fun u hu=>((HG.1.2.2.2 x).2 u hu).1
  obtain ⟨mC,mQ,_⟩:=VisitCoefficientPhysicalNodes.finite C hr.1 hr.2 hsm x Y Q hY hQ (Ψ x) hpres
  have eq(j:Cube C.p):qdelta C.frame hr.1 hr.2 x (table Y r x (Ψ x)) j=
      (fun z:V (Fin dim)×V (Fin dim)=>actualForce C.frame hr.1 hr.2 (x,z) j-table Q r x (Ψ x) j z):=
    funext (fun z=>congrArg (fun y=>actualForce C.frame hr.1 hr.2 (x,z) j-y)
      (force_table C hr.1 hr.2 x Y Q hQ (Ψ x) j z))
  have hqL(j:Cube C.p):MemLp (qdelta C.frame hr.1 hr.2 x (table Y r x (Ψ x)) j) 2 γ:=by
    rw [eq]
    exact mQ j
  have Hpost:=VisitGaussianNativeLocalCenterTransfer.actual C.frame hr.1 hr.2 x
    (table Y r x (Ψ x)) γ (2*e) (by positivity) mC hqL (fun j=>(hres j).1) (fun j=>(hres j).2)
  obtain ⟨hl,hR,hcontract⟩:=frame_price C
  have hc:(C.frame.lip:ℝ)*C.frame.localBound≤1/4:=by simpa only [hl,hR] using hcontract
  have hden:0<1-(C.frame.lip:ℝ)*C.frame.localBound:=by linarith
  have hcost:2*e/(1-(C.frame.lip:ℝ)*C.frame.localBound)≤4*e:=by
    apply (div_le_iff₀ hden).2
    nlinarith only [mul_le_mul_of_nonneg_right hc he,he]
  have hLip:(C.frame.lip:ℝ)≤1:=hl.trans_le C.pars.2.1
  intro j P D DC DQ
  refine ⟨⟨(hres j).1,(hres j).2.trans ((by linarith only [he]:2*e≤4*e).trans hrate)⟩,
    ⟨mC j,(Hpost j).1.trans (hcost.trans hrate)⟩,⟨mQ j,?_⟩⟩
  have H:=(Hpost j).2
  rw [eq] at H
  exact H.trans ((mul_le_of_le_one_left (div_nonneg (by positivity) hden.le) hLip).trans (hcost.trans hrate))
end
end ColdStartV13.VisitGaussianNativePostfitChild

#print axioms ColdStartV13.VisitGaussianNativePostfitChild.actual
