import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0903ClockRemainderJacobian
import ColdStartV13.VisitTerminalNativeUpperPhysical
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! The conditional transport of the true chart remainder uses the
retained derivative matrix, not the norm of the unattenuated drift.
It works for the very same vector version proved by the spare-score CE. -/
namespace ColdStartV13.V0903ClockRemainderTransport
open MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning (Space ArraySpace)
open ColdStartV13.VisitNativeAncestralDensity (State)
open ColdStartV13.VisitNativeTraceRead (atom peek)
open ColdStartV13.VisitTerminalActualUpperLaw (Block pack unpack equiv step reads)
open ColdStartV13.VisitTerminalNativeUpperScores (read)
open ColdStartV13.V0903ClockRemainderJacobian (matrix source_spare tangent_spare continuous_matrix)
noncomputable section
variable {d n:ℕ}
local notation "X" => Space d
local notation "A" => ArraySpace (n+1) d
local notation "S" => State d (n+1)
local notation "B" => Block d n
local notation "γ" => stdGaussian X

theorem actual (μ:Measure S)[IsProbabilityMeasure μ]
    (C:S≃S)(hc:ContDiff ℝ 2 C)(hi:Continuous C.symm)
    (ht:∀y w,C (y+atom (Fin.last n) w)=C y+atom (Fin.last n) w)
    (v u:Fin (n+1)→ℝ)(hu:∀i,i≠Fin.last n→u i=v i)
    (σ τ:ℝ)(Z:S→X)(W:S→X)
    (iz:Integrable Z μ)(ir:Integrable (fun y=>matrix C v y (Z y)) μ):
    let O:=fun z:S×X=>read σ τ (pack z.1,z.2)
    let P:=μ.prod γ
    let m:=(inferInstance:MeasurableSpace B).comap O
    P[(Z ∘ Prod.fst)|m]=ᵐ[P] (W ∘ unpack ∘ O) →
    P[(fun z:S×X=>matrix C v z.1 (Z z.1))|m]=ᵐ[P]
      fun z=>matrix C u (unpack (O z)) (W (unpack (O z))):=by
  intro O P m hZ
  have cd:=hc.differentiable (by norm_num)
  have e (z:S×X):matrix C u (unpack (O z))=matrix C v z.1:=by
    have hU:unpack (O z)=step σ τ z.1 z.2:=by
      change (equiv d n).symm (read σ τ (pack z.1,z.2))=_
      rw [←reads];exact (equiv d n).symm_apply_apply _
    rw [hU,tangent_spare C cd (Fin.last n) ht v u hu]
    exact source_spare C cd (Fin.last n) ht v z.1 _
  have hmat:StronglyMeasurable[m] (fun z:S×X=>matrix C v z.1):=by
    have H:Measurable[m] ((matrix C u ∘ unpack) ∘ O):=
      ((continuous_matrix C hc hi u).comp (equiv d n).symm.continuous).measurable.comp
        (Measurable.of_comap_le le_rfl)
    exact (funext e) ▸ H.stronglyMeasurable
  let L:=ContinuousLinearMap.id ℝ (X→L[ℝ]A)
  have h:=condExp_bilin_of_stronglyMeasurable_left L hmat (ir.comp_fst γ) (iz.comp_fst γ)
  filter_upwards [h,hZ] with z h hz
  change P[(fun z:S×X=>matrix C v z.1 (Z z.1))|m] z=matrix C v z.1 (P[(Z ∘ Prod.fst)|m] z) at h
  change P[(Z ∘ Prod.fst)|m] z=W (unpack (O z)) at hz
  rw [e z,←hz,h]

end
end ColdStartV13.V0903ClockRemainderTransport
#assert_standard_axioms ColdStartV13.V0903ClockRemainderTransport.actual
