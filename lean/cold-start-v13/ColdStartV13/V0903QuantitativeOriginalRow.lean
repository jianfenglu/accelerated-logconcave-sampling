import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.VisitTerminalNativeUpperReadFields
import ColdStartV13.VisitTerminalWeightedRows

/-! The two precision endpoints in OriginalNoisyEndpointStatement.Bound
are identically the signed rows used by the KL-loss and physical-clock
comparisons. This identity holds for every h,p, before averaging. -/
namespace ColdStartV13.V0903QuantitativeOriginalRow
open Real MeasureTheory ProbabilityTheory InnerProductSpace
open VisitArrayConditioning (Space)
open VisitNativeAncestralDensity (State)
open VisitNativeTraceRead (peek)
open VisitTerminalPaddedFrame (act ldir ncol rho)
open VisitTerminalFrozenSide (Z side pair)
open VisitTerminalRankLift (gain)
open VisitTerminalRowLikelihood (var)
open VisitTerminalCalibratedDirect (lo)
open scoped MeasureTheory
noncomputable section
variable {m d:ℕ}
local notation "X" => Space d
local notation "S" => State d (m+1)
local notation "γ" => stdGaussian X

theorem actual (μ:Measure S)[IsProbabilityMeasure μ](η:Fin m→ℝ)(i:Fin m)(h p:ℝ)
    (U Z₀ F₀:S→X)(iz:MemLp Z₀ 2 μ)(if₀:MemLp F₀ 2 μ):
    let P:=(μ.prod γ).prod γ
    let b:=gain p
    let χ:=(rho η)⁻¹^2
    let f:=pair (d:=d) (act η) (ldir η)
    let O:=fun t:Z m d×X=>(side (ncol η i) t.1,VisitTerminalMarkedBayes.center b h (f t.1)+sqrt (var b χ p h) • t.2)
    let l:=lo (fun t:S=>t.1) (fun t j=>peek j.castSucc t) (peek (Fin.last m)) η i h p
    let u:=fun t:Z m d×X=>U t.1.1
    let z:=fun t:Z m d×X=>Z₀ t.1.1
    let g:=fun t:Z m d×X=>F₀ t.1.1
    (∫t,inner ℝ (P[u|MeasurableSpace.comap O inferInstance] t) (P[z|MeasurableSpace.comap O inferInstance] t+(1+h) • P[g|MeasurableSpace.comap O inferInstance] t) ∂P)=
       V0903QuantitativeSignedRead.signed P l u (fun t=>z t+(1+h) • g t):=by
  intro P b χ f O l u z g
  have e:O=l:=funext (VisitTerminalOriginalReadSameLo.actual η i h p)
  rw [←e]
  have zz:Integrable z P:=((iz.comp_fst γ).comp_fst γ).integrable (by norm_num)
  have ff:Integrable g P:=((if₀.comp_fst γ).comp_fst γ).integrable (by norm_num)
  have ce:=VisitTerminalWeightedRows.linear P O z g zz ff 1 (1+h)
  simp only [one_smul] at ce
  apply integral_congr_ae
  filter_upwards [ce] with t ht
  rw [ht]
end
end ColdStartV13.V0903QuantitativeOriginalRow
#assert_standard_axioms ColdStartV13.V0903QuantitativeOriginalRow.actual
