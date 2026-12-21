import ColdStartV13.VisitImpulseLocalLeadingClock
import ColdStartV13.ComparisonImpulseGrowth
import ColdStartV13.VisitContinuousReadoutGrowth

/-! Qualitative regularity of exactly the original clock residual.
It is C² even in the physical center and globally Lipschitz on the
three raw inputs for each clock value. The architecture is only the
finite actual contraction followed by finite original readouts. -/
namespace ColdStartV13.VisitImpulseLocalResidualRegularity
open Set Finset
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ComparisonTableTree
open ColdStartV13.ComparisonTableTree.Frame ColdStartV13.ComparisonImpulseGrowth
open ColdStartV13.VisitGrid ColdStartV13.VisitShift ColdStartV13.VisitCoefficients
open ColdStartV13.LocalZeroGainBlock ColdStartV13.LocalResidualNodes
open ColdStartV13.VisitImpulseLocalLeadingClock
open ColdStartV13.VisitLocalMomentumTableEnergy ColdStartV13.VisitLocalOutputTableEnergy
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing
open ColdStartV13.VisitContinuousReadoutGrowth ColdStartV13.ComparisonMomentStep
open scoped NNReal
noncomputable section
variable {d : ℕ}
local notation "E"=>V (Fin d)
local notation "T"=>E×(E×E)

theorem force_two (C:Data d) {v:ℝ} (hv:0<v) : ContDiff ℝ 2 (C.frame.force v) := by
  rw [force_eq]
  exact ClockTableHessian.actual_physical_force_smooth C.hk C.pars.1 C.hU C.hsc C.hlip C.x₀ C.hmode v hv 2

theorem joint (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (u:ℝ) :
    ContDiff ℝ 2 (localResidual C.frame hr hr1 u) := by
  have rows (j:Cube C.p):ContDiff ℝ 2 (fun a:T=>actualForce C.frame hr hr1 a j):=
    actualForce_contDiff C.frame hr hr1 (fun _ hv _=>force_two C hv) (by norm_num) j
  have rowSum (w:Cube C.p→ℝ):ContDiff ℝ 2 (fun a:T=>∑j,w j • actualForce C.frame hr hr1 a j):=
    ContDiff.sum fun j _=>(rows j).const_smul _
  have hC:ContDiff ℝ 2 (fittedC C.frame hr hr1 u) :=
    (contDiff_fst.comp contDiff_snd).add (rowSum _)
  have hG:ContDiff ℝ 2 (fun a:T=>deriv (fun t=>fittedG C.frame hr hr1 t a) u):=by
    simp_rw [(fittedG_hasDerivAt C.frame hr hr1 u _).deriv]
    exact (rowSum _).const_smul _
  have hR:0<r*C.q^2:=mul_pos hr (sq_pos_of_pos C.frame.q_pos)
  have hF:ContDiff ℝ 2 (fun a:T=>outForce C.frame r a.1 (fittedC C.frame hr hr1 u a)):=
    (force_two C hR).comp (contDiff_fst.add (hC.const_smul _))
  exact ((((force_two C hr).comp contDiff_fst).sub hF).const_smul (1/2:ℝ)).sub hG

theorem lipschitz (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1) (u:ℝ) :
    ∃ L:ℝ≥0,LipschitzWith L (localResidual C.frame hr hr1 u) := by
  let x:T→E:=Prod.fst
  let w:T→E:=fun a=>a.2.1
  let g:T→E:=fun a=>a.2.2
  have hX:LipschitzWith 1 x:=LipschitzWith.prod_fst
  have hP:LipschitzWith 1 (Prod.snd:T→E×E):=LipschitzWith.prod_snd
  have hW₀:LipschitzWith 1 (Prod.fst:E×E→E):=LipschitzWith.prod_fst
  have hG₀:LipschitzWith 1 (Prod.snd:E×E→E):=LipschitzWith.prod_snd
  have hW:LipschitzWith 1 w:=by
    change LipschitzWith 1 (Prod.fst ∘ (Prod.snd:T→E×E))
    simpa only [one_mul] using (hW₀.comp hP)
  have hG:LipschitzWith 1 g:=by
    change LipschitzWith 1 (Prod.snd ∘ (Prod.snd:T→E×E))
    simpa only [one_mul] using (hG₀.comp hP)
  obtain ⟨K,hK⟩:=localRight_lipschitz C.p C.q C.L r hX hW hG
  have hS:=solve_lipschitz _ _ (C.frame.local_force_lip hr hr1)
    (C.frame.local_row r hr hr1) C.frame.local_contract
  let Krow:=C.frame.lip*(1*((1-C.frame.lip*C.frame.localBound)⁻¹*K))
  have rows (j:Cube C.p):LipschitzWith Krow (fun a:T=>actualForce C.frame hr hr1 a j):=
    (C.frame.local_force_lip hr hr1 j).comp ((pi_eval_lipschitz j).comp (hS.comp hK))
  have rowSum (k:Cube C.p→ℝ):∃K:ℝ≥0,
      LipschitzWith K (fun a:T=>∑j,k j • actualForce C.frame hr hr1 a j):=by
    let M:ℝ≥0:=∑j,‖k j‖₊
    have hM(j:Cube C.p):|k j|≤(M:ℝ):=by
      have hh:‖k j‖₊≤M:=Finset.single_le_sum (f:=fun l:Cube C.p=>‖k l‖₊)
        (fun _ _=>zero_le) (Finset.mem_univ j)
      rw [←Real.norm_eq_abs]
      exact NNReal.coe_le_coe.mpr hh
    exact ⟨_,weighted_chart_lipschitz (fun j a=>actualForce C.frame hr hr1 a j)
      (fun (_:Unit) j=>k j) rows (fun _ j=>hM j) ()⟩
  let Kc:=VisitCoefficientAllClockRows.coeff C.p C.q C.L r u false false true
  obtain ⟨KcLip,hC₀⟩:=rowSum Kc
  have hC : LipschitzWith (1+KcLip) (fittedC C.frame hr hr1 u) := by
    have eq:(fittedC C.frame hr hr1 u)=fun a:T=>a.2.1+∑j,Kc j • actualForce C.frame hr hr1 a j := by
      funext a
      exact VisitCoefficientAllClockRows.native_eq C.frame hr hr1 a.1 u false false true a.2
    rw [eq]
    exact hW.add hC₀
  obtain ⟨KdLip,hD₀⟩:=rowSum (wgt C true u)
  have hD : LipschitzWith KdLip (fun a:T=>deriv (fun t=>fittedG C.frame hr hr1 t a) u) := by
    have eq:(fun a:T=>deriv (fun t=>fittedG C.frame hr hr1 t a) u)=
      (fun a:T=>∑j,wgt C true u j • actualForce C.frame hr hr1 a j):=by
      funext a
      exact dot_spare C hr hr1 a.1 u a.2
    exact eq.symm ▸ hD₀
  have hq:0<C.q:=C.frame.q_pos
  have hρ:0<r*C.q^2:=mul_pos hr (sq_pos_of_pos hq)
  have hρ1:r*C.q^2≤1:=(mul_le_of_le_one_right hr.le (C.frame.q_ceil.trans (by norm_num))).trans hr1
  let aOut:=r*endpoint (C.q^2)
  have hOut:LipschitzWith _ (fun a:T=>outForce C.frame r a.1 (fittedC C.frame hr hr1 u a)):=
    (C.frame.force_lip hρ hρ1).comp (hX.add (smul_lipschitz hC aOut))
  exact ⟨_,(smul_lipschitz (((C.frame.force_lip hr hr1).comp hX).sub hOut) (1/2:ℝ)).sub hD⟩

end
end ColdStartV13.VisitImpulseLocalResidualRegularity
#print axioms ColdStartV13.VisitImpulseLocalResidualRegularity.joint
#print axioms ColdStartV13.VisitImpulseLocalResidualRegularity.lipschitz
