import ColdStartV13.VisitImpulseLocalOriginSlice
import ColdStartV13.VisitGaussianNativeCubePrice
import ColdStartV13.VisitCoefficientActualEightPortWiring
import ColdStartV13.VisitCoefficientScheduledValuePrice
import ColdStartV13.VisitCoefficientAnalyticAbsorption
/-! The actual local endpoint defect, under fresh W alone. The other
original slot can have any value, hence also its actual tilt law. -/
namespace ColdStartV13.VisitImpulseLocalClockOriginDefect
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledTableAddresses
open ColdStartV13.ComparisonTableTree ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitCoefficientLocalCPrecision ColdStartV13.VisitCoefficientNativeValueRows
open ColdStartV13.VisitCoefficientArbitraryOrbit ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitImpulseLocalOriginSlice ColdStartV13.VisitCoefficientSpareViaPosition
open ColdStartV13.QuadratureTensor ColdStartV13.VisitGrid ColdStartV13.QuadratureError
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficients ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitGaussianInitialMismatch
open scoped NNReal ContDiff
noncomputable section
variable {d:ℕ}
local notation "E"=>V (Fin d)
local notation "Z"=>E×E

def defect (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x w:E):E:=
  (1/2:ℝ) • (out C r x (flow C hr hr1 (x,w) (endpoint (C.q^2)))-
    out C r x (clockRow C hr hr1 x false 0 (w,0)))

theorem defect_read (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (x:E) (z:Z):
    defect C hr hr1 x z.1=
      (1/2:ℝ) • (out C r x (flow C hr hr1 (x,z.1) (endpoint (C.q^2)))-
        out C r x (clockRow C hr hr1 x false 0 z)):=by
  rw [defect,fitted_initial C hr hr1 x z.1 0 z.2]

theorem actual (target:ℕ):
    ∃Amin:ℕ,∀{d:ℕ} (C:Data d) (_hA:Amin≤C.A) (i:Root C.p) (a:Prefix C.p C.H) (x:V (Fin d)),
    let hr:=radius_bounds C.frame.q_pos C.frame.q_ceil i.val (List.ofFn a.2)
    let H:=defect C hr.1 hr.2 x
    MemLp H 2 (stdGaussian (V (Fin d))) ∧
      (∫w,‖H w‖^2 ∂stdGaussian (V (Fin d)))≤(base C)⁻¹^target:=by
  let B:=target+1
  refine ⟨max 8040 (2*(2*(B+8)+3)+1),?_⟩
  intro d C hA i a x hr H
  let r:=radius C.q i.val (List.ofFn a.2)
  let γ:=stdGaussian (V (Fin d))
  let Γ:=γ.prod γ
  let ε:=(base C)⁻¹
  let b:ℝ:=ε^(B+8)
  let ψ:ℝ:=(C.q^2)^2/C.L
  let eW:ℝ:=(3*r)*(C.L*b)+((1/2:ℝ)/ψ)*(C.L*b)
  let eG:ℝ:=(1/2:ℝ)*(2*b)+(2*r*ψ)*b
  have hB:2≤base C:=(list_budget C i a).1
  have hε₀:0≤ε:=inv_nonneg.mpr ((by norm_num:(0:ℝ)≤2).trans hB)
  have hε₁:ε≤1:=inv_le_one_of_one_le₀ ((by norm_num:(1:ℝ)≤2).trans hB)
  have hb:0≤b:=pow_nonneg hε₀ _
  have hr₀:0<r:=hr.1
  have hq:C.q>0:=C.frame.q_pos
  have hL:0<(C.L:ℝ):=by exact_mod_cast (zero_lt_one.trans_le C.pars.2.2)
  have hW:0≤eW:=by dsimp [eW,ψ];positivity
  have hG:0≤eG:=by dsimp [eG,ψ];positivity
  have hc₀:8040≤C.A:=(le_max_left _ _).trans hA
  have hc₁:2*(2*(B+8)+3)+1≤C.A:=(le_max_right _ _).trans hA
  have hDim:(d:ℝ)≤(2:ℝ)^C.L:=(list_budget C i a).2.1
  obtain ⟨A,φ,Ψ,G⟩:=VisitCoefficientActualEightPortWiring.physical C hr.1 hr.2
  have HH:CubeBound C r A (Ψ x) x b:=
    VisitGaussianNativeCubePrice.actual C B hc₀ hc₁ hDim hr.1 hr.2 A φ Ψ G.1 G.2.1 x
  have hwg:=VisitCoefficientScheduledValuePrice.price C hr.1 A φ Ψ G.1 G.2.1 G.2.2.2.1
    G.2.2.1 G.2.2.2.2 x hb hb HH.1 HH.2.1
  have hw(t:ℝ)(ht:t∈unit)(v:ℝ)(hv:v∈unit)(c:ℝ)(hc:c∈unit):
      MemLp (werr C r x (Ψ x) A t v c) 2 Γ ∧ rms Γ (werr C r x (Ψ x) A t v c)≤eW:=
    (hwg t ht v hv c hc).1
  have hg(j:Cube C.p):MemLp (gerr C r x (Ψ x) A j) 2 Γ ∧ rms Γ (gerr C r x (Ψ x) A j)≤eG:=by
    rw [gerr_eq]
    exact (hwg _ (node_mem_unitInterval _ _) _ (node_mem_unitInterval (2^C.p) j.2.1) _
       (node_mem_unitInterval (2^C.p) j.2.2)).2
  have hbnd:eW+(eW+eG)/3≤2*ε^B:=by
    have h:= (VisitCoefficientAnalyticAbsorption.actual C i a B b b hb hb le_rfl le_rfl).2.2
    change (3*r*(C.L:ℝ)*b+((1/2:ℝ)/ψ)*(C.L:ℝ)*b)+
      ((3*r*(C.L:ℝ)*b+((1/2:ℝ)/ψ)*(C.L:ℝ)*b)+2*((1/2:ℝ)+r*ψ)*b)/3≤2*ε^B at h
    calc
      _ = (3*r*(C.L:ℝ)*b+((1/2:ℝ)/ψ)*(C.L:ℝ)*b)+
        ((3*r*(C.L:ℝ)*b+((1/2:ℝ)/ψ)*(C.L:ℝ)*b)+2*((1/2:ℝ)+r*ψ)*b)/3 := by
          dsimp [eW,eG]
          ring
      _≤_:=h
  obtain ⟨Y,Q,hY,hQ,_⟩:=VisitCoefficientGaussianNodeTransfer.native C hr.1 hr.2 x
  let S:=fun (z:(V (Fin d)×V (Fin d))) t=>A t 0 z.1 z.2
  have hS:=VisitCoefficientArbitraryOrbit.scalar C r A φ Ψ G.1
  have hf(w:V (Fin d)):flow C hr.1 hr.2 (x,w) (endpoint (C.q^2))=φ x w:=
    (VisitCoefficientZeroSkewOrbit.read C hr.1 hr.2 x S hS (φ x) (G.1.2.2.1 x)).2 w
  have hzero:(0:ℝ)∈unit:=by norm_num [unit]
  have hC:=VisitCoefficientLocalCPrecision.actual C hr.1 hr.2 x Y Q hY hQ
    (Ψ x) A G.1.1 G.1.2.1 (fun v hv=>((G.1.2.2.2 x).2 v hv).1)
    eW eG hW hG hw hg 0 hzero
  let D:(V (Fin d)×V (Fin d))→V (Fin d):=fun z=>clockRow C hr.1 hr.2 x false 0 z-flow C hr.1 hr.2 (x,z.1) (endpoint (C.q^2))
  have eqD:D=(fun z=>fittedC C.frame hr.1 hr.2 0 (x,z)-A (endpoint (C.q^2)) 0 x (Ψ x 0 z).1):=by
    funext z
    rw [(G.1.2.2.2 x).1 z]
    change clockRow C hr.1 hr.2 x false 0 z-flow C hr.1 hr.2 (x,z.1) (endpoint (C.q^2))=_
    rw [←G.1.2.2.1 x,hf]
    rfl
  have hD:MemLp D 2 Γ ∧ rms Γ D≤2*ε^B:=by
    rw [eqD]
    exact ⟨hC.1,hC.2.trans hbnd⟩
  have hI:Continuous H:=by
    have he:H=fun w:V (Fin d)=>(1/2:ℝ) • (out C r x (φ x w)-out C r x (clockRow C hr.1 hr.2 x false 0 (w,0))):=by
      funext w
      change defect C hr.1 hr.2 x w=_
      rw [defect,hf]
    rw [he]
    have hF:Continuous (out C r x):=(smooth_out C hr.1 x).continuous
    have hW:Continuous (fun w:V (Fin d)=>clockRow C hr.1 hr.2 x false 0 (w,0)):=by
      change Continuous (fun w:V (Fin d)=>w+∑j,thetaW C.p r (1/2) (C.q^2) C.L 0 1 (1/2) j •
        VisitImpulseLocalLeadingClock.row C hr.1 hr.2 x j (w,0))
      apply continuous_id.add
      apply continuous_finsetSum
      intro j _
      have hh:Continuous (fun w:V (Fin d)=>VisitImpulseLocalLeadingClock.row C hr.1 hr.2 x j (w,0)):=
        (row_smooth C hr.1 hr.2 x j).continuous.comp (continuous_id.prodMk continuous_const)
      exact hh.const_smul (thetaW C.p r (1/2) (C.q^2) C.L 0 1 (1/2) j)
    have hh:Continuous (fun w:V (Fin d)=>out C r x (φ x w)-out C r x (clockRow C hr.1 hr.2 x false 0 (w,0))):=
      (hF.comp (G.2.2.2.2 x).1.continuous).sub (hF.comp hW)
    exact hh.const_smul (1/2:ℝ)
  obtain ⟨_hs,hLip⟩:=gain_lip C hr.1 hr.2 x
  have hv:‖(1/2:ℝ)‖≤1:=by norm_num
  have hk:C.a*(r*endpoint (C.q^2))≤1:=by
    exact (mul_le_of_le_one_right C.pars.1.le
      ((mul_le_of_le_one_right hr.1.le (endpoint_le_one _)).trans hr.2)).trans C.pars.2.1
  have hPoint(z:(V (Fin d)×V (Fin d))):‖H z.1‖≤‖D z‖:=by
    change ‖defect C hr.1 hr.2 x z.1‖≤_
    rw [defect_read,norm_smul]
    have hN:=hLip.norm_sub_le (flow C hr.1 hr.2 (x,z.1) (endpoint (C.q^2)))
      (clockRow C hr.1 hr.2 x false 0 z)
    change ‖out C r x (flow C hr.1 hr.2 (x,z.1) (endpoint (C.q^2)))-
        out C r x (clockRow C hr.1 hr.2 x false 0 z)‖≤
      (C.a*(r*endpoint (C.q^2)))*‖flow C hr.1 hr.2 (x,z.1) (endpoint (C.q^2))-
        clockRow C hr.1 hr.2 x false 0 z‖ at hN
    calc _≤‖out C r x (flow C hr.1 hr.2 (x,z.1) (endpoint (C.q^2)))-
        out C r x (clockRow C hr.1 hr.2 x false 0 z)‖:=mul_le_of_le_one_left (norm_nonneg _) hv
         _≤_:=hN.trans ((mul_le_of_le_one_left (norm_nonneg _) hk).trans_eq (norm_sub_rev _ _))
  have hM:MemLp (H ∘ (Prod.fst:(V (Fin d)×V (Fin d))→V (Fin d))) 2 Γ:=
    hD.1.norm.mono' (hI.comp continuous_fst).stronglyMeasurable.aestronglyMeasurable
      (ae_of_all _ hPoint)
  have mp:MeasurePreserving (Prod.fst:(V (Fin d)×V (Fin d))→V (Fin d)) Γ γ:=measurePreserving_fst
  have hM':MemLp H 2 γ:=by
    rw [←mp.map_eq]
    exact (memLp_map_measure_iff hI.stronglyMeasurable.aestronglyMeasurable mp.measurable.aemeasurable).2 hM
  have hiX:Integrable (fun z:(V (Fin d)×V (Fin d))=>‖H z.1‖^2) Γ:=
    (memLp_two_iff_integrable_sq_norm hM.aestronglyMeasurable).mp hM
  have hiD:Integrable (fun z:(V (Fin d)×V (Fin d))=>‖D z‖^2) Γ:=
    (memLp_two_iff_integrable_sq_norm hD.1.aestronglyMeasurable).mp hD.1
  refine ⟨hM',?_⟩
  calc
    (∫w,‖H w‖^2 ∂γ)=(∫z:(V (Fin d)×V (Fin d)),‖H z.1‖^2 ∂Γ):=by
      rw [←mp.map_eq]
      exact integral_map mp.measurable.aemeasurable (hI.norm.pow 2).aestronglyMeasurable
    _≤∫z:(V (Fin d)×V (Fin d)),‖D z‖^2 ∂Γ:=integral_mono hiX hiD (fun z=>pow_le_pow_left₀ (norm_nonneg _) (hPoint z) 2)
    _≤(2*ε^B)^2:=by
      rw [VisitCoefficientGaussianResidualPrice.rms_sq Γ D hD.1]
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hD.2 _
    _≤ε^target:=by
      have hx:ε≤1/2:=by simpa only [one_div] using (inv_le_inv₀
        (lt_of_lt_of_le (by norm_num) hB) (by norm_num:(0:ℝ)<2)).2 hB
      have hA:2*ε^B≤ε^target:=by
        dsimp [B]
        rw [pow_succ,show (2:ℝ)*(ε^target*ε)=(2*ε)*ε^target by ring]
        exact mul_le_of_le_one_left (pow_nonneg hε₀ _) (by linarith only [hx])
      exact (pow_le_pow_left₀ (by positivity) hA _).trans (by
        nlinarith only [mul_nonneg (pow_nonneg hε₀ target)
          (sub_nonneg.mpr (pow_le_one₀ hε₀ hε₁ (n:=target)))])
end
end ColdStartV13.VisitImpulseLocalClockOriginDefect
#print axioms ColdStartV13.VisitImpulseLocalClockOriginDefect.defect_read
#print axioms ColdStartV13.VisitImpulseLocalClockOriginDefect.actual

