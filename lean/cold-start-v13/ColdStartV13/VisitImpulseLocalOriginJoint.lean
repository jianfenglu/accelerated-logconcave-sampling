import ColdStartV13.VisitImpulseLocalClockOriginDefect
import ColdStartV13.VisitCoefficientFreshPhysicalCenter
import ColdStartV13.VisitCoefficientActiveBudget
import ColdStartV13.VisitCoefficientRetainedRows
/-! The negligible opening endpoint on the actual coefficient-one
array law. Only W is refreshed; the active G and score stay native. -/
namespace ColdStartV13.VisitImpulseLocalOriginJoint
open Set MeasureTheory ProbabilityTheory Real
open ColdStartV13.GaussianSobolev (V)
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitRetainedArrayBayes
open ColdStartV13.ClockScheduledHstarPrice ColdStartV13.ClockScheduledRetainedColumn
open ColdStartV13.ClockScheduledTableAddresses ColdStartV13.ComparisonTableTree
open ColdStartV13.VisitCoefficientRetainedRows ColdStartV13.VisitCoefficientPhysicalDyadic
open ColdStartV13.VisitCoefficientFreshPhysicalCenter ColdStartV13.VisitCoefficientFreshRefresh
open ColdStartV13.VisitCoefficientPhysicalPath ColdStartV13.VisitCoefficientActiveBudget
open ColdStartV13.VisitCoefficientEarlierCenters ColdStartV13.VisitCoefficientJointHessianPrice
open ColdStartV13.VisitCoefficientSourceBochner
open ColdStartV13.VisitCoefficientCanonicalSkew ColdStartV13.VisitCoefficientZeroSkewOrbit
open ColdStartV13.VisitCoefficientConcreteMatrices ColdStartV13.VisitCoefficientArbitraryOrbit
open ColdStartV13.VisitCoefficientActualEightPortWiring
open ColdStartV13.VisitImpulseLocalLeadingClock ColdStartV13.VisitImpulseLocalClockOriginDefect
open ColdStartV13.VisitShift ColdStartV13.VisitCoefficients ColdStartV13.LocalZeroGainBlock
open ColdStartV13.LocalResidualNodes ColdStartV13.ComparisonPhysicalDraws
open ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.GainSkewScalar
open scoped ENNReal ContDiff
noncomputable section

set_option maxHeartbeats 350000 in
theorem canonical_endpoint_cont {d:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun z:V (Fin d)×V (Fin d)=>flow C hr hr1 z (endpoint (C.q^2))):=by
  let b:=endpoint (C.q^2)
  have hq:=gain_range C
  have hb:0<b:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1/2) hq.1
  obtain ⟨A,φ,Ψ,G⟩:=VisitCoefficientActualEightPortWiring.physical C hr hr1
  have hs:∀z,flow C hr hr1 z b=A b 0 z.1 z.2:=by
    intro z
    rw [←G.1.2.2.1 z.1 z.2]
    exact (VisitCoefficientZeroSkewOrbit.read C hr hr1 z.1 _ (scalar C r A φ Ψ G.1) (φ z.1)
      (G.1.2.2.1 z.1)).2 z.2
  let map:=fun z:V (Fin d)×V (Fin d)=>(b,(0:ℝ),z.1,z.2)
  have hMap:Continuous map:=continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have contA:Continuous (fun z:V (Fin d)×V (Fin d)=>A b 0 z.1 z.2):=by
    apply continuousOn_univ.mp
    exact G.2.1.continuousOn.comp hMap.continuousOn
      (fun _ _=>⟨⟨by change -((b+1)/2)<b; linarith only [hb],
        by change b<(b+1)/2; linarith only [hq.2]⟩,mem_univ _⟩)
  exact contA.congr (fun z=>(hs z).symm)

set_option maxHeartbeats 350000 in
theorem fitted_endpoint_cont {d:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun z:V (Fin d)×V (Fin d)=>clockRow C hr hr1 z.1 false 0 (z.2,0)):=by
  change Continuous (fun z:V (Fin d)×V (Fin d)=>z.2+∑j,thetaW C.p r (1/2) (C.q^2) C.L 0 1 (1/2) j •
    actualForce C.frame hr hr1 (z.1,z.2,0) j)
  apply continuous_snd.add
  apply continuous_finsetSum
  intro j _
  have hcj:Continuous (fun a:V (Fin d)×V (Fin d)=>actualForce C.frame hr hr1 (a.1,a.2,0) j):=
    (actualForce_contDiff C.frame hr hr1 (fun s hs _=>force_c1 C s hs) one_ne_zero j).continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  exact hcj.const_smul (thetaW C.p r (1/2) (C.q^2) C.L 0 1 (1/2) j)

theorem out_joint_cont {d:ℕ} (C:Data d) {r:ℝ} (hr:0<r):
    Continuous (fun z:V (Fin d)×V (Fin d)=>out C r z.1 z.2):=by
  let b:=endpoint (C.q^2)
  obtain ⟨hb₀,hb₁⟩:=gain_range C
  have hb:0<b:=lt_of_lt_of_le (by norm_num) hb₀
  have ht:0<(1-b)*(1+b):=mul_pos (sub_pos.mpr hb₁) (by linarith only [hb])
  have hh:0<sqrt (1-b^2):=sqrt_pos.mpr (by nlinarith only [ht])
  let f:=C.frame.force (r*sqrt (1-b^2))
  let h:=fun z:V (Fin d)×V (Fin d)=>z.1+(r*b) • z.2
  have Hs:Continuous (fun z:V (Fin d)×V (Fin d)=>(r*b) • z.2):=continuous_snd.const_smul (r*b)
  have Hh:Continuous h:=continuous_fst.add Hs
  have eq:(fun z:V (Fin d)×V (Fin d)=>out C r z.1 z.2)=f∘h:=by
    funext z
    change meanForce (gibbs (scaledPotential C.U C.a)) (scaledPotential C.U C.a)
      (r*sqrt (1-b^2)) (h z)=C.frame.force (r*sqrt (1-b^2)) (h z)
    exact (congrFun (congrFun (force_eq C) _) _).symm
  rw [eq]
  exact (force_c1 C _ (mul_pos hr hh)).continuous.comp Hh

set_option maxHeartbeats 350000 in
theorem joint_cont {d:ℕ} (C:Data d) {r:ℝ} (hr:0<r) (hr1:r≤1):
    Continuous (fun z:V (Fin d)×V (Fin d)=>defect C hr hr1 z.1 z.2):=by
  let b:=endpoint (C.q^2)
  let P:=fun z:V (Fin d)×V (Fin d)=>(z.1,flow C hr hr1 z b)
  let Q:=fun z:V (Fin d)×V (Fin d)=>(z.1,clockRow C hr hr1 z.1 false 0 (z.2,0))
  let F:=fun z:V (Fin d)×V (Fin d)=>out C r z.1 z.2
  have hB:Continuous (fun z:V (Fin d)×V (Fin d)=>flow C hr hr1 z b):=canonical_endpoint_cont C hr hr1
  have hc:Continuous (fun z:V (Fin d)×V (Fin d)=>clockRow C hr hr1 z.1 false 0 (z.2,0)):=fitted_endpoint_cont C hr hr1
  have hOut:Continuous F:=out_joint_cont C hr
  have hP:Continuous P:=continuous_fst.prodMk hB
  have hQ:Continuous Q:=continuous_fst.prodMk hc
  have H₁:Continuous (F∘P):=hOut.comp hP
  have H₂:Continuous (F∘Q):=hOut.comp hQ
  have H:Continuous (fun z=>(1/2:ℝ) • ((F∘P) z-(F∘Q) z)):=(H₁.sub H₂).const_smul (1/2:ℝ)
  exact H.congr (fun z=>rfl)
end
end ColdStartV13.VisitImpulseLocalOriginJoint
#print axioms ColdStartV13.VisitImpulseLocalOriginJoint.canonical_endpoint_cont
#print axioms ColdStartV13.VisitImpulseLocalOriginJoint.fitted_endpoint_cont
#print axioms ColdStartV13.VisitImpulseLocalOriginJoint.out_joint_cont
#print axioms ColdStartV13.VisitImpulseLocalOriginJoint.joint_cont
