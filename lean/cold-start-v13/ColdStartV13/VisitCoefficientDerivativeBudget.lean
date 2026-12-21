import ColdStartV13.VisitCoefficientDerivativeStencils
import ColdStartV13.VisitGaussianAnalyticStencil
namespace ColdStartV13.VisitCoefficientDerivativeBudget
open Set Filter Finset MeasureTheory ProbabilityTheory Real
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitCoefficients ColdStartV13.VisitGrid ColdStartV13.VisitGaussianNativeTensorRows
open ColdStartV13.VisitCoefficientAllClockRows ColdStartV13.VisitCoefficientDerivativeStencils
open ColdStartV13.VisitRMS
noncomputable section
variable {Ω E:Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem scalar (μ:Measure Ω) (f:Ω→E) (a B:ℝ) (ha:0≤a)
    (hf:MemLp f 2 μ ∧ rms μ f≤B):MemLp (a • f) 2 μ ∧ rms μ (a • f)≤a*B:=by
  refine ⟨hf.1.const_smul _,?_⟩
  rw [rms_smul,abs_of_nonneg ha]
  exact mul_le_mul_of_nonneg_left hf.2 ha

theorem weighted (μ:Measure Ω) [SFinite μ] (w:ℝ→ℝ) (L B:ℝ) (Q F:ℝ→Ω→E)
    (hL:0≤L) (hB:0≤B) (hw:Continuous w) (hcap:∀v∈unit,|w v|≤L)
    (hV:∀v∈unit,MemLp (Q v-F v) 2 μ ∧ rms μ (Q v-F v)≤B)
    (hQ:∀z,ContinuousOn (fun v=>Q v z) unit) (hF:∀z,ContinuousOn (fun v=>F v z) unit)
    (hm:∀v∈unit,Measurable (Q v-F v)):
    let Δ:=fun z=>(∫v in (0:ℝ)..1,w v • Q v z)-(∫v in (0:ℝ)..1,w v • F v z)
    MemLp Δ 2 μ ∧ rms μ Δ≤L*B:=by
  intro Δ
  let J:=fun v=>Q v-F v
  have H:=VisitGaussianIntegratedError.weighted μ J w L B hB hL hw.continuousOn hcap hV
    (fun z=>(hQ z).sub (hF z)) hm 1 (by norm_num [unit])
  have eq:Δ=(fun z=>∫v in (0:ℝ)..1,w v • J v z):=by
    funext z
    let inf (T:ℝ→Ω→E) (h:∀z',ContinuousOn (fun v=>T v z') unit):IntervalIntegrable (fun v=>w v • T v z) volume 0 1:=
      (hw.continuousOn.smul (h z)).intervalIntegrable_of_Icc zero_le_one
    rw [show Δ z=(∫v in (0:ℝ)..1,w v • Q v z)-(∫v in (0:ℝ)..1,w v • F v z) from rfl,←intervalIntegral.integral_sub (inf Q hQ) (inf F hF)]
    exact intervalIntegral.integral_congr (fun v _=>(smul_sub (w v) (Q v z) (F v z)).symm)
  rw [eq]
  simpa only [one_mul] using H

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem combine (μ:Measure Ω) (r α L BV BS BU:ℝ) (hr:0≤r) (hα:0≤α)
    (dU dS dL dR:Ω→E)
    (hU:MemLp dU 2 μ ∧ rms μ dU≤L*BU) (hS:MemLp dS 2 μ ∧ rms μ dS≤L*BS)
    (hL:MemLp dL 2 μ ∧ rms μ dL≤BV) (hR:MemLp dR 2 μ ∧ rms μ dR≤BV)
    (b term:Bool):
    let R:Ω→E:=if b then (1/2:ℝ) • (dL-dR) else (if term then 0 else r • dU)-α • dS
    let D:ℝ:=if b then BV else (if term then 0 else r*L*BU)+α*L*BS
    MemLp R 2 μ ∧ rms μ R≤D:=by
  intro R D
  cases b
  · obtain ⟨mS,eS⟩:=scalar μ dS α (L*BS) hα hS
    cases term
    · obtain ⟨mU,eU⟩:=scalar μ dU r (L*BU) hr hU
      exact ⟨mU.sub mS,(rms_sub_le μ mU mS).trans ((add_le_add eU eS).trans_eq (by change _=r*L*BU+α*L*BS;ring))⟩
    · change MemLp (0-α • dS) 2 μ ∧ rms μ (0-α • dS)≤0+α*L*BS
      rw [zero_sub,zero_add];refine ⟨mS.neg,?_⟩
      simpa only [rms,eLpNorm_neg,mul_assoc] using eS
  · have h:=scalar μ (dL-dR) (1/2) (BV+BV) (by norm_num) ⟨hL.1.sub hR.1,(rms_sub_le μ hL.1 hR.1).trans (add_le_add hL.2 hR.2)⟩
    exact ⟨h.1,h.2.trans_eq (by change (1/2:ℝ)*(BV+BV)=BV;ring)⟩
omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem spare (μ:Measure Ω) (BV:ℝ) (dL dR:Ω→E)
    (hL:MemLp dL 2 μ ∧ rms μ dL≤BV) (hR:MemLp dR 2 μ ∧ rms μ dR≤BV):
    MemLp ((1/2:ℝ) • (dL-dR)) 2 μ ∧ rms μ ((1/2:ℝ) • (dL-dR))≤BV:=by
  have h:=scalar μ (dL-dR) (1/2) (BV+BV) (by norm_num) ⟨hL.1.sub hR.1,(rms_sub_le μ hL.1 hR.1).trans (add_le_add hL.2 hR.2)⟩
  exact ⟨h.1,h.2.trans_eq (by ring)⟩

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem terminal (μ:Measure Ω) (α L BS:ℝ) (hα:0≤α) (dS:Ω→E)
    (hS:MemLp dS 2 μ ∧ rms μ dS≤L*BS):
    MemLp ((-α) • dS) 2 μ ∧ rms μ ((-α) • dS)≤α*L*BS:=by
  refine ⟨hS.1.const_smul _,?_⟩
  rw [rms_smul,abs_neg,abs_of_nonneg hα]
  exact (mul_le_mul_of_nonneg_left hS.2 hα).trans_eq (by ring)

end
end ColdStartV13.VisitCoefficientDerivativeBudget
#print axioms ColdStartV13.VisitCoefficientDerivativeBudget.weighted
#print axioms ColdStartV13.VisitCoefficientDerivativeBudget.combine

