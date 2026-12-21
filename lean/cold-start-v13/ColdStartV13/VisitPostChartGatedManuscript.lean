import ColdStartV13.VisitPostChartAbsoluteCompletion
import Mathlib.MeasureTheory.Group.Prod
import ColdStartV13.VisitPostChartGatedAssembly
import ColdStartV13.VisitTerminalSharpAll
import ColdStartV13.VisitPostChartPhysicalRaw
import ColdStartV13.VisitPostChartNative
import ColdStartV13.VisitPostChartSpatial
import ColdStartV13.VisitTerminalPhysicalPrice
import ColdStartV13.VisitActualTameRetained
namespace ColdStartV13.VisitPostChartTranslated
open Set MeasureTheory ProbabilityTheory InnerProductSpace
open ColdStartV13.RelativeDeBruijn ColdStartV13.VisitPostChartFourthTransport
open scoped ENNReal Gradient
noncomputable section
variable {d n:ℕ}
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitFullArrayChart
local notation "X" => Space d
local notation "E" => ArraySpace n d
local notation "S" => State d n
def shift (b:E→X) (hb:Measurable b) : S ≃ᵐ S where
  toFun z:=(z.1+b z.2,z.2)
  invFun z:=(z.1-b z.2,z.2)
  left_inv z:=by simp
  right_inv z:=by simp
  measurable_toFun:=(measurable_fst.add (hb.comp measurable_snd)).prodMk measurable_snd
  measurable_invFun:=(measurable_fst.sub (hb.comp measurable_snd)).prodMk measurable_snd
theorem haar (b:E→X) (hb:Measurable b) :
    MeasurePreserving (shift b hb) (vol d n) (vol d n) := by
  let V:Measure X:=volume
  let A:Measure E:=volume
  have hG : Measurable (Function.uncurry (fun e:E=>fun x:X=>x+b e)) := measurable_snd.add (hb.comp measurable_fst)
  have hT:MeasurePreserving (fun t:E×X=>(t.1,t.2+b t.1)) (A.prod V) (A.prod V):=
    (MeasurePreserving.id A).skew_product hG (ae_of_all A (fun e=>(measurePreserving_add_right V (b e)).map_eq))
  exact (Measure.measurePreserving_swap (μ:=A) (ν:=V)).comp (hT.comp (Measure.measurePreserving_swap (μ:=V) (ν:=A)))
theorem translated_law {μ:Measure S} {g:S→ℝ} (hμ:μ=densityLaw (vol d n) g) (hg:Measurable g)
    (b:E→X) (hb:Measurable b) :
    μ.map (shift b hb)=densityLaw (vol d n) (g ∘ (shift b hb).symm) := by
  let T:=shift b hb
  have hT:=haar b hb
  rw [hμ]
  ext1 a ha
  rw [Measure.map_apply T.measurable ha]
  unfold densityLaw
  rw [withDensity_apply _ (T.measurable ha),withDensity_apply _ ha]
  have H:=hT.setLIntegral_comp_preimage ha (f:=fun z=>ENNReal.ofReal (g (T.symm z))) (ENNReal.measurable_ofReal.comp (hg.comp T.symm.measurable))
  simpa only [T,Function.comp_apply,MeasurableEquiv.symm_apply_apply] using H
/-- At the actual translated law, the conditional absolute gradient for Y=X+b(A)
with any side-dependent reference. No measurability of J or c in the side is needed. -/
theorem actual {μ:Measure S} {g:S→ℝ} (hμ:μ=densityLaw (vol d n) g)
    (hg:ContDiff ℝ 2 g) (hp:∀z,0<g z) {Q:ℝ} (h4:fourth μ g≤ENNReal.ofReal Q) (hQ:0≤Q)
    (b:E→X) (hb:Measurable b) (J:E→X→ℝ) (hJ:∀e,Differentiable ℝ (J e)) (c:E→ℝ) :
    let T:=shift b hb
    let ν:=μ.map T
    let f:=g ∘ T.symm
    let u:=fun z:S=>gradient (fun y=>Real.log (f (y,z.2))+J z.2 y+c z.2) z.1-gradient (J z.2) z.1
    ν=densityLaw (vol d n) f ∧ Integrable (fun z=>‖u z‖^4) ν ∧ (∫z,‖u z‖^4 ∂ν)≤Q := by
  intro T ν f u
  have h:=VisitPostChartSpatialLaw.real_bound μ g hg hp J hJ (fun e=>-b e) c h4 hQ
  let Y:=fun z:S=>gradient (fun x=>Real.log (g (x+(-b z.2),z.2))+J z.2 x+c z.2) (z.1-(-b z.2))-gradient (J z.2) (z.1-(-b z.2))
  have he : (fun z=>‖u (T z)‖^4)=fun z=>‖Y z‖^4 := by
    funext z
    change ‖gradient (fun x=>Real.log (g (x-b z.2,z.2))+J z.2 x+c z.2) (z.1+b z.2)-gradient (J z.2) (z.1+b z.2)‖^4 = ‖gradient (fun x=>Real.log (g (x+(-b z.2),z.2))+J z.2 x+c z.2) (z.1-(-b z.2))-gradient (J z.2) (z.1-(-b z.2))‖^4
    simp [sub_eq_add_neg]
  refine ⟨translated_law hμ hg.continuous.measurable b hb,T.measurableEmbedding.integrable_map_iff.2 ?_,?_⟩
  · change Integrable (fun z=>‖u (T z)‖^4) μ
    rw [he];exact h.1
  · change (∫z,‖u z‖^4 ∂μ.map T)≤Q
    rw [T.measurableEmbedding.integral_map,he]
    exact h.2
end
end ColdStartV13.VisitPostChartTranslated
#print axioms ColdStartV13.VisitPostChartTranslated.actual

namespace ColdStartV13.VisitPostChartGatedManuscript
open ColdStartV13.VisitFiniteRayEnvelope ColdStartV13.VisitLocalReadoutGrowth ColdStartV13.VisitRootMomentumInverse ColdStartV13.ComparisonTableTree ColdStartV13.ComparisonTableTree.Frame
open Set MeasureTheory
open ColdStartV13.VisitStackPriceCalculus
open scoped NNReal
open ColdStartV13.VisitTerminalAllLabels ColdStartV13.VisitTerminalAllNodeTape
open ColdStartV13.VisitTerminalActualTreeShear ColdStartV13.VisitTerminalFullArrayPack
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.VisitActualTraceSlots ColdStartV13.VisitNativeTraceRead ColdStartV13.VisitTerminalRealizeInput
open ColdStartV13.VisitTerminalUnitTaggedDensity ColdStartV13.VisitActualMixedGainTape ColdStartV13.VisitReducedInitialRow
open ColdStartV13.VisitLocalActualRayEnvelope ColdStartV13.VisitTerminalAllVisitChart
open ColdStartV13.ScheduledComparisonLaw ColdStartV13.ComparisonTableBounds ColdStartV13.GibbsCurvature
open ColdStartV13.GainActualForwardClock ColdStartV13.ComparisonPhysicalDraws ColdStartV13.VisitContinuousReadoutGrowth
open ColdStartV13.ExponentialSquareMoment ColdStartV13.RelativeDeBruijn

open ColdStartV13.VisitPostChartFourthTransport ColdStartV13.VisitPostChartPhysicalRaw ColdStartV13.VisitPostChartSpatial
open Module InnerProductSpace
open scoped ENNReal Gradient
noncomputable section
set_option maxHeartbeats 1100000
open ColdStartV13.VisitPostChartEveryStep ColdStartV13.VisitPostChartManuscriptCost ColdStartV13.VisitPostChartGeometricCost
open ColdStartV13.QuadratureError ColdStartV13.Quadrature ColdStartV13.VisitController ColdStartV13.VisitGrid ColdStartV13.VisitTriangularTrace ColdStartV13.VisitAncestralStack
open ColdStartV13.VisitTerminalSharpShear ColdStartV13.VisitTerminalSharpTree ColdStartV13.VisitTerminalBlockPrice
theorem absolute : ∃ C₀:ℕ,∀{A B d:ℕ} {ε κ:ℝ} (_:16*(B+10)≤A) (hk:1≤κ) (_:κ≤Precision.size d ε ^ B)
    {U:Space d→ℝ} (hSC:StrongConvexOn univ κ⁻¹ U) (hU:ContDiff ℝ 1 U) (hLip:∀x y,‖fderiv ℝ U x-fderiv ℝ U y‖≤‖x-y‖)
    (x₀:Space d) (hmode:∀x,U x₀≤U x),
    let s:=Precision.depthExponent A (Precision.size d ε)
    let K:=2^s
    let L:=Precision.bits A K s
    let depth:=K/2-1
    let p:=s*A
    let n:=M p depth
    let last:=Fin.last (physicalCount p depth+VisitTerminalAllLabels.size p depth)
    ∀(r:ℝ) (_:r∈Icc (0:ℝ) 1) (mask:N p depth→Option UBox),∃(C:State d n≃State d n) (F:ComparisonTableTree.Frame p (Precision.q A K) (L:ℝ) (Space d)),
      (∃(hA:90≤A) (hK:16≤K) (hc:A^2≤K),F=posteriorFrame hA hK rfl hc hk hSC hU hLip x₀ hmode) ∧
      ContDiff ℝ 3 C ∧ ContDiff ℝ 3 C.symm ∧
      (∀x,peek last (C x)=peek last x) ∧ (∀x w,C (x+atom last w)=C x+atom last w) ∧
      (∀ g₁ g₂ x,let z := draw g₁ g₂ (pack p depth d x)
        (C x).1=x.1 ∧ rootReadout F g₁ g₂ r z=x.1+(r/2) • peek (slot none) (C x) ∧
        ∀w:N p depth,(peek (slot (some (.inl w))) (C x),peek (slot (some (.inr w))) (C x)) =
          match mask w with
          | none => (peek (slot (some (.inl w))) x,peek (slot (some (.inr w))) x)
          | some u => actualLocalReadout F g₁ g₂ w.val u z) ∧
      ∀(history:ℕ→ℝ×ℝ) (jstep time:ℕ) (g₁ g₂:ℝ)
        (ζ:Fin (paddedRows p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂).length→ℝ) (_:∀i,0≤ζ i) (_:∀i,ζ i≤1)
        {v:ℝ} (_:10≤v),
        let hh:=congrArg (·+1) (paddedRows_length p (depth+1) (VisitTerminalAllLabels.size p depth) g₁ g₂)
        let μ:=reindex hh (allRaw F depth (Precision.ξ A K κ) history jstep (depth+1) (VisitTerminalAllLabels.size p depth) time g₁ g₂ (paths p depth) ζ v)
        ∃g,μ.map C=densityLaw (vol d n) g ∧ ContDiff ℝ 2 g ∧ (∀z,0<g z) ∧
          ∀(a:ArraySpace n d→Space d) (ha:Measurable a) (J:ArraySpace n d→Space d→ℝ), (∀e,Differentiable ℝ (J e)) →
            ∀ c:ArraySpace n d→ℝ,
              let T:=VisitPostChartTranslated.shift a ha
              let ν:=(μ.map C).map T
              let f:=g ∘ T.symm
              let score:=fun z:State d n=>gradient (fun y=>Real.log (f (y,z.2))+J z.2 y+c z.2) z.1-gradient (J z.2) z.1
              ν=densityLaw (vol d n) f ∧ Integrable (fun z=>‖score z‖^4) ν ∧ (∫z,‖score z‖^4 ∂ν)≤(2:ℝ)^(L*C₀) := by
  obtain ⟨C₀,hbudget⟩:=VisitPostChartManuscriptCost.quantitative 20
  refine ⟨C₀,?_⟩
  intro A B d ε κ hAB hk hm U hSC hU hLip x₀ hmode s K L depth p n last r hr mask
  have hA:90≤A:=by omega
  have hc:A^2≤K:=(Precision.selected_fit A (Precision.size d ε)).1
  have hK:16≤K:=by nlinarith
  have hTy:K=2^s:=rfl
  let F:= posteriorFrame hA hK hTy hc hk hSC hU hLip x₀ hmode
  obtain ⟨C,hC,hI,hD,hH,hfix,he,htrue⟩:=VisitPostChartGatedNative.actual hA hK hTy hc hk hSC hU hLip x₀ hmode depth (by dsimp [depth];omega) r hr mask
  refine ⟨C,F,⟨hA,hK,hc,rfl⟩,hC,hI,hfix,he,fun s t x=>⟨(htrue s t x).1,(htrue s t x).2.2⟩,?_⟩
  intro hist j tm g₁ g₂ ζ h0 h1 v hv hh μ
  let l:= 1+9*((n:ℝ)+1)
  let h:=((n:ℝ)+1)*(cap A K hK:ℝ)
  have hl:0≤l:=by dsimp [l];positivity
  have hhs:0≤h:=by dsimp [h];positivity
  have hg:=VisitPostChartGeometricCost.physical hA hK hTy hc
  have hξ : 0<Precision.ξ A K κ :=(VisitPostChartClockRank.parameters hAB (zero_le_one.trans hk) hm).2.1
  have hhcap : h≤((2:ℝ)^L)^20 := by
    change ((n:ℝ)+1)*(cap A K hK:ℝ)≤_
    simpa only [cap,NNReal.coe_add,NNReal.coe_mul,NNReal.coe_ofNat] using hg.2
  have hcost:=hbudget hAB (zero_le_one.trans hk) hm hl hg.1 hhs hhcap
  obtain ⟨g,hμ,hreg,hpos,hfour,_⟩:=VisitPostChartGeneralCertificate.produce hA hK hTy hc hk hSC hU hLip x₀ hmode C hC hI hl hhs (fun x=>hD (C x)) hH hξ hist j tm g₁ g₂ ζ h0 h1 hv
  exact ⟨g,hμ,hreg,hpos,fun a ha J hJ c=>VisitPostChartTranslated.actual hμ hreg hpos (hfour.trans hcost) (by positivity) a ha J hJ c⟩
end
end ColdStartV13.VisitPostChartGatedManuscript
#print axioms ColdStartV13.VisitPostChartGatedManuscript.absolute
