import ColdStartV13.V0903QuantitativeJointUpper
import ColdStartV13.V0903DiagonalNativeTower
import ColdStartV13.V0903QuantitativePrecision

/-! Put the lifted and diagonal pairings on the *same* original tape:
the upper law of (Uβ,zβ) is transported jointly by the spare rotation,
while the projected position mark is transported by the conditional tower.
The only resulting loss is the momentum square in the KL rate. -/
namespace ColdStartV13.V0903QuantitativeLiftToDiagonal
open MeasureTheory ProbabilityTheory Real InnerProductSpace
open VisitTerminalCalibratedDirect (lo hi measurable_lo measurable_hi)
open VisitTerminalPaddedFrame (rho dirs)
open V0903QuantitativeJointUpper (one two)
open scoped MeasureTheory
noncomputable section
variable {m:ℕ}{A S E:Type*}[MeasurableSpace A]
  [NormedAddCommGroup S][NormedSpace ℝ S][MeasurableSpace S][BorelSpace S][SecondCountableTopology S]
  [NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E][MeasurableSpace E][BorelSpace E]
local notation "γ" => stdGaussian E

omit [NormedSpace ℝ S] in
theorem actual (μ:Measure A)[IsProbabilityMeasure μ](Y:A→S)(T:A→Fin m→E)(X:A→E)
    (mY:Measurable Y)(mT:Measurable T)(mX:Measurable X)(U:A→E)(mU:Measurable U)(iU:Integrable U μ)
    (u z:((S×(Fin m→E))×E)→E)(mu:StronglyMeasurable u)(mz:StronglyMeasurable z)
    (η:Fin m→ℝ)(i:Fin m)(mass:∑j,(η j)^2≤1/128){p:ℝ}(hp:10≤p):
    let B:=μ.prod γ
    let P:=B.prod γ
    let H:=hi Y T X η p
    let L:=lo Y T X η i (1/p) p
    let table:=MeasurableSpace.comap L inferInstance
    let raw:=fun w:(A×E)×E=>U w.1.1
    let Q:=two (fun w=>(Y w,T w)) X p (rho η)⁻¹
    B[U ∘ Prod.fst|MeasurableSpace.comap H inferInstance]=ᵐ[B] u ∘ H →
    MemLp u 2 (B.map H) → MemLp z 2 (B.map H) →
    ∀w:(A×E)×E→E,StronglyMeasurable[table] w→MemLp w 2 P→
    |(∫t,inner ℝ (u t) (z t) ∂B.map H)-(∫t,inner ℝ (P[raw|table] t) (w t) ∂P)|≤
      ((∫t,‖u t‖^2 ∂B.map H)+(∫t,‖z (Q t)-w t‖^2 ∂P))/2:=by
  intro B P H L table raw Q hu iu iz w mw iw
  let : MeasurableSpace ((A×E)×E) := Prod.instMeasurableSpace
  let f:=fun w:A=>(Y w,T w)
  let δ:=(rho η)⁻¹
  have mf:Measurable f:=mY.prodMk mT
  have hδ:δ^2<p:=by
    have a:=(dirs η i mass).2.2.2.2.2.2.2
    dsimp only [δ];linarith
  have amp:=VisitTerminalPaddedSpareBound.amplitude η i mass hp
  have eq:one f X p δ=H:=funext (fun t=>Prod.ext rfl (by
    dsimp only [one,VisitTerminalSpareNativeLaw.spareRead];rw [amp.1,amp.2];rfl))
  have mp:MeasurePreserving Q P (B.map H):=eq ▸ V0903QuantitativeJointUpper.preserving μ f X mf mX hδ
  have ml:Measurable L:=(measurable_lo Y mY T mT X mX η i (1/p)).comp ((measurable_const (a:=p)).prodMk measurable_id)
  have tower:=V0903DiagonalNativeTower.actual μ Y T X mY mT mX U mU iU u mu η i mass hp hu
  have ce:P[raw|table]=ᵐ[P] P[u ∘ Q|table]:=tower.2.2
  let F:=fun t=>inner ℝ (u t) (z t)
  let G:=fun t=>‖u t‖^2
  have hf:StronglyMeasurable F:=mu.inner mz
  have hg:StronglyMeasurable G:=mu.norm.pow _
  have ef:(∫t,inner ℝ (u t) (z t) ∂B.map H)=∫t,F (Q t) ∂P:=by
    rw [←mp.map_eq,integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable]
  have eg:(∫t,‖u t‖^2 ∂B.map H)=∫t,G (Q t) ∂P:=by
    rw [←mp.map_eq,integral_map mp.measurable.aemeasurable hg.aestronglyMeasurable]
  have ec:(∫t,inner ℝ (P[raw|table] t) (w t) ∂P)=∫t,inner ℝ (P[u ∘ Q|table] t) (w t) ∂P:=
    integral_congr_ae (ce.mono (fun t ht=>congrArg (fun v=>inner ℝ v (w t)) ht))
  rw [ef,eg,ec]
  exact V0903QuantitativePrecision.fixed P ml.comap_le (u ∘ Q) (z ∘ Q) w
    (iu.comp_measurePreserving mp) (iz.comp_measurePreserving mp) iw mw

end
end ColdStartV13.V0903QuantitativeLiftToDiagonal
#assert_standard_axioms ColdStartV13.V0903QuantitativeLiftToDiagonal.actual
