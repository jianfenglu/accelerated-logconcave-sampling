import ColdStartV13.V0903QuantitativeLiftToDiagonal
import ColdStartV13.V0903QuantitativeSignedRead
import ColdStartV13.VisitTerminalWeightedRows

/-! The source-only representation of the two signed terminal pairings. The
upper C_f is compared with the diagonal C_(1/p) on the same two innovations;
the squared momentum defect is literally the first term in the loss rate. -/
namespace ColdStartV13.V0903QuantitativeSignedComparison
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open VisitTerminalCalibratedDirect (lo hi measurable_lo measurable_hi)
open VisitTerminalPaddedFrame (rho)
open VisitTerminalRankLift (gain)
open V0903QuantitativeJointUpper (two)
open V0903QuantitativeSignedRead (signed)
open scoped MeasureTheory
noncomputable section
variable {m:ℕ}{A S E:Type*}[MeasurableSpace A]
  [NormedAddCommGroup S][NormedSpace ℝ S][MeasurableSpace S][BorelSpace S][SecondCountableTopology S]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
local notation "γ" => stdGaussian E

omit [NormedSpace ℝ S] in
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(T:A→Fin m→E)(X:A→E)
    (mY:Measurable Y)(mT:Measurable T)(mX:Measurable X)(U Z F:A→E)
    (mU:Measurable U)(iU:MemLp U 2 μ)(iZ:MemLp Z 2 μ)(iF:MemLp F 2 μ)
    (u z:((S×(Fin m→E))×E)→E)(mu:StronglyMeasurable u)(mz:StronglyMeasurable z)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p):
    let β:=gain p
    let B:=μ.prod γ
    let P:=B.prod γ
    let H:=hi Y T X η p
    let L:=lo Y T X η i (1/p) p
    let table:=MeasurableSpace.comap L inferInstance
    let old:=fun w:(A×E)×E=>Z w.1.1+(1+1/p) • F w.1.1
    let w:=P[fun t=>β • old t|table]
    let Q:=two (fun t=>(Y t,T t)) X p (rho η)⁻¹
    B[U ∘ Prod.fst|MeasurableSpace.comap H inferInstance]=ᵐ[B] u ∘ H →
    B[Z ∘ Prod.fst|MeasurableSpace.comap H inferInstance]=ᵐ[B] z ∘ H →
    MemLp u 2 (B.map H) → MemLp z 2 (B.map H) →
    |signed B H (U ∘ Prod.fst) (Z ∘ Prod.fst)-
      signed (mA:=Prod.instMeasurableSpace) P L (fun t=>U t.1.1) old|≤
      ((∫t,‖u t‖^2 ∂B.map H)+(∫t,‖z (Q t)-β⁻¹ • w t‖^2 ∂P))/2:=by
  intro β B P H L table old w Q hu hz iu iz
  let : MeasurableSpace ((A×E)×E) := Prod.instMeasurableSpace
  have mh:Measurable H:=(measurable_hi Y mY T mT X mX η).comp
    ((measurable_const (a:=p)).prodMk measurable_id)
  have ml:Measurable L:=(measurable_lo Y mY T mT X mX η i (1/p)).comp
    ((measurable_const (a:=p)).prodMk measurable_id)
  have iOld:MemLp old 2 P:=((iZ.comp_fst γ).comp_fst γ).add (((iF.comp_fst γ).comp_fst γ).const_smul _)
  have hb:0<β:=sqrt_pos.mpr (div_pos (by linarith) (by linarith))
  let W:=fun t:(A×E)×E=>β⁻¹ • w t
  have msub:table ≤ (Prod.instMeasurableSpace : MeasurableSpace ((A×E)×E)):=ml.comap_le
  have ib:MemLp (fun t:(A×E)×E=>β • old t) 2 P:=iOld.const_smul β
  have iw₀:MemLp w 2 P:=OUProjection.memLp_condExp msub ib
  have iw:MemLp W 2 P:=iw₀.const_smul β⁻¹
  have mw₀:StronglyMeasurable[table] w:=stronglyMeasurable_condExp
  have mw:StronglyMeasurable[table] W:=mw₀.const_smul β⁻¹
  have ew:W=ᵐ[P] P[old|table]:=by
    have cc:=condExp_smul (μ:=P) β old table
    filter_upwards [cc] with t ht
    change β⁻¹ • P[β • old|table] t=P[old|table] t
    rw [ht,Pi.smul_apply,smul_smul,inv_mul_cancel₀ hb.ne',one_smul]
  have left:=V0903QuantitativeSignedRead.represented B H mh (U ∘ Prod.fst) (Z ∘ Prod.fst) u z mu mz hu hz
  have right:(∫t,inner ℝ (P[(fun t=>U t.1.1)|table] t) (W t) ∂P)=
      signed P L (fun t=>U t.1.1) old:=integral_congr_ae (ew.mono (fun t ht=>congrArg (inner ℝ _) ht))
  rw [←left,←right]
  exact V0903QuantitativeLiftToDiagonal.actual μ Y T X mY mT mX U mU (iU.integrable (by norm_num)) u z mu mz
    η i mass hp hu iu iz W mw iw
end
end ColdStartV13.V0903QuantitativeSignedComparison
#assert_standard_axioms ColdStartV13.V0903QuantitativeSignedComparison.actual
