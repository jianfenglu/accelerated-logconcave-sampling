import ColdStartV13.V13SignedAngularGeometryCoreBundle
import ColdStartV13.VisitGaussianLiteralAngularMoment
import ColdStartV13.VisitGaussianFitGaussianPull
import ColdStartV13.VisitGaussianTerminalPackedMoment
import ColdStartV13.VisitGaussianFitCubeSupport
import ColdStartV13.VisitGaussianActualSpareRead
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ContDiff
open ColdStartV13.ImplicitRowVolterra ColdStartV13.V13OrderedGainGeometry ColdStartV13.V13GainPhysicalRows
open ColdStartV13.RegSpaceForceIdentity ColdStartV13.SignedAngularSource ColdStartV13.SignedAngularOrderedLift
open ColdStartV13.GaussianSobolev ColdStartV13.GibbsCurvature ColdStartV13.ForceMixing ColdStartV13.SignedAngularVelocityGaussian
open ColdStartV13.VisitGrid
open ColdStartV13.ImplicitRowBlockLift ColdStartV13.VisitGaussianFixedCenter
open ColdStartV13.VisitGaussianActualSpareRead ColdStartV13.VisitGaussianClockPairLaw

open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open ColdStartV13.VisitGaussianCanonicalAngularPull ColdStartV13.VisitGaussianMeasurableSlices
open ColdStartV13.SignedAngularMixedPartial ColdStartV13.SignedAngularActualDomain ColdStartV13.SignedAngularChart
open ColdStartV13.GainAngleRead ColdStartV13.GainAngleFlow ColdStartV13.VisitGaussianInteriorTrueForce
namespace ColdStartV13.VisitGaussianAngleSliceConsumer
noncomputable section
variable {ι:Type} [Fintype ι]
local notation "E"=>V ι
local notation "W"=>V (Bool×ι)
local notation "X"=>GainInput (J:=Bool) (ι:=ι)
local notation "Path"=>C(UnitInterval,E)
local notation "Γ"=>(Measure.prod (stdGaussian E) (stdGaussian E))

theorem profiles (Q:ℝ×X→Path) {t ψ:ℝ}
    (hQ:ContDiffOn ℝ ∞ Q (region t ψ))
    (hd:∀c∈unit,t^2+(signedAngle ψ c)^2<1)
    (x:E) (Ψ:E×E→E×E) (hΨ:MeasurePreserving Ψ Γ Γ) (i:ι):
    let G:=fun c z=>Q (c,packed x (Ψ z).1 (Ψ z).2) ⟨1,by norm_num⟩ i
    let J:=fun n c z=>iteratedDeriv n (fun s=>G s z) c
    (∀n z,ContinuousOn (fun c=>J n c z) unit) ∧
    (∀n c,c∈unit→∀z,HasDerivAt (fun s=>J n s z) (J (n+1) c z) c) ∧
    (∀n c,c∈unit→Measurable (J n c)) ∧
    (∀n c,c∈unit→∀B:ℝ,
      (let I:=fun z:E×E=>iteratedDeriv n (fun s=>Q (s,packed x z.1 z.2) ⟨1,by norm_num⟩) c i
       MemLp I 2 Γ ∧ (∫z,(I z)^2 ∂Γ)≤B) →
      MemLp (J n c) 2 Γ ∧ (∫z,(J n c z)^2 ∂Γ)≤B):=by
  intro G J
  let ev:Path→L[ℝ]E:=ContinuousMap.evalCLM ℝ (⟨1,by norm_num⟩:UnitInterval)
  let π:E→L[ℝ]ℝ:=PiLp.proj (𝕜:=ℝ) 2 (fun _ : ι=>ℝ) i
  let q:=fun p:ℝ×X=>π (ev (Q p))
  have hq(c)(hc:c∈unit)(y:X):ContDiffAt ℝ ∞ q (c,y):=(π.comp ev).contDiff.contDiffAt.comp _
    (hQ.contDiffAt ((region_open t ψ).mem_nhds (hd c hc)))
  have hc(n)(c)(hc:c∈unit)(z:E×E):
      ContDiffAt ℝ ∞ (iteratedDeriv n (fun s=>G s z)) c:=by
    induction n with
    | zero=>
        rw [iteratedDeriv_zero]
        let w:=packed x (Ψ z).1 (Ψ z).2
        have hl:ContDiffAt ℝ ∞ (fun s:ℝ=>(s,w)) c:=contDiffAt_id.prodMk contDiffAt_const
        change ContDiffAt ℝ ∞ (q ∘ fun s:ℝ=>(s,w)) c
        exact (hq c hc w).comp c hl
    | succ n ih=>
        rw [iteratedDeriv_succ]
        exact ih.derivWithin (by simp)
  have hm(n)(c)(hc:c∈unit):Measurable (fun y:X=>iteratedDeriv n (fun s=>q (s,y)) c):=by
    apply Continuous.measurable
    apply continuous_iff_continuousAt.mpr
    intro y
    have H:ContDiffAt ℝ (n+0:ℕ) q (c,y):=(hq c hc y).of_le (by simp)
    exact (slice_mixed n 0 (f:=q) H).continuousAt
  have hp:Continuous (fun w:E×E=>packed x w.1 w.2):=by
    rw [show (fun w:E×E=>packed x w.1 w.2)=
      (fun w=>includeBlock none x+twoBlocks (join w)) from funext (fun z=>(packed_join x z).symm)]
    exact continuous_const.add (twoBlocks.continuous.comp join.continuous)
  have Eval(n)(c)(hc:c∈unit)(y:X):
      iteratedDeriv n (fun s=>q (s,y)) c=iteratedDeriv n (fun s=>Q (s,y) ⟨1,by norm_num⟩) c i:=by
    have hQ':ContDiffAt ℝ n (fun s=>Q (s,y)) c:=
      ((hQ.contDiffAt ((region_open t ψ).mem_nhds (hd c hc))).of_le (by simp)).comp c
        (contDiffAt_id.prodMk contDiffAt_const)
    change iteratedDeriv n ((π.comp ev) ∘ fun s=>Q (s,y)) c=
      π (iteratedDeriv n (ev ∘ fun s=>Q (s,y)) c)
    simp only [iteratedDeriv,(π.comp ev).iteratedFDeriv_comp_left hQ' le_rfl,ev.iteratedFDeriv_comp_left hQ' le_rfl]
    rfl
  refine ⟨fun n z c hc'=> (hc n c hc' z).continuousAt.continuousWithinAt,?_,?_,?_⟩
  · intro n c hc' z
    have e:J (n+1) c z=deriv (fun s=>J n s z) c:=congrFun iteratedDeriv_succ c
    rw [e]
    exact ((hc n c hc' z).differentiableAt (by simp)).hasDerivAt
  · intro n c hc'
    exact (hm n c hc').comp (hp.measurable.comp hΨ.measurable)
  · intro n c hc' B hB
    let I:=fun z:E×E=>iteratedDeriv n (fun s=>Q (s,packed x z.1 z.2) ⟨1,by norm_num⟩) c i
    have HI:MemLp I 2 Γ ∧ (∫z,(I z)^2 ∂Γ)≤B:=hB
    have he:J n c=I ∘ Ψ:=funext (fun z=>Eval n c hc' (packed x (Ψ z).1 (Ψ z).2))
    rw [he]
    refine ⟨HI.1.comp_measurePreserving hΨ,?_⟩
    have hm':AEStronglyMeasurable (fun z=>(I z)^2) (Measure.map Ψ Γ):=by
      rw [hΨ.map_eq];exact HI.1.integrable_sq.aestronglyMeasurable
    have e:=integral_map hΨ.aemeasurable hm'
    rw [hΨ.map_eq] at e
    exact e.symm.le.trans HI.2
end
end ColdStartV13.VisitGaussianAngleSliceConsumer
#print axioms ColdStartV13.VisitGaussianAngleSliceConsumer.profiles
