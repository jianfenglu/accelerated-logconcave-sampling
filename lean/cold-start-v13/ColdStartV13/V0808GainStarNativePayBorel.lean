import ColdStartV13.StandardAxiomAudit
import ColdStartV13.VisitActualAngularMixed
import ColdStartV13.VisitActualMatrixAdjoint
import ColdStartV13.VisitNativeArrayBilinear
import ColdStartV13.VisitNativeTraceRead
import ColdStartV13.VisitNativeTranslatedReference
import ColdStartV13.VisitPositionMixedScore
import ColdStartV13.VisitRelativeScoreSlots
import ColdStartV13.VisitFullArrayThirdChart
import ColdStartV13.V0808BorelSpatialJets
import ColdStartV13.V0808GainChronologicalFieldBorel
import ColdStartV13.V0808MixedT4NativeDensityBorelCore
import ColdStartV13.VisitLiteralColumnVelocity

/-! Borel representatives of the two original paid traces. Momentum,
likelihood, radius and angular column are the literal ambient objects.
Only the OFF-domain precision is clamped, not the observed law. -/
namespace ColdStartV13.V0808GainStarNativePayBorel
open MeasureTheory ProbabilityTheory ContinuousLinearMap InnerProductSpace
open VisitArrayConditioning VisitNativeAncestralDensity
open VisitLiteralColumnVelocity (liftColumnCLM)
open VisitActualAngularMixed (Z correction correction_literal arrayJac)
open VisitAmbientGainPDE (mid raw raw_jets)
open VisitNativeTranslatedReference (ref reference_density)
open VisitChartContinuity (obs)
open VisitJointPhaseWhite (Joint)
open VisitNativeArrayBilinear (G B)
open VisitPositionMixedScore (siteGradient momScore momScore_smooth momScore_eq_gradient)
open VisitRelativeScoreSlots (right)
open VisitNativeTraceRead (atom)
open VisitActualMatrixAdjoint (std)
open scoped ContDiff Gradient RealInnerProductSpace BigOperators
noncomputable section
variable {d n : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" => State d n
local notation "A" => ArraySpace n d

private theorem applied {T E F : Type*} [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace (E→L[ℝ]F)] [BorelSpace (E→L[ℝ]F)] [SecondCountableTopology (E→L[ℝ]F)]
    (f : T→E→L[ℝ]F) (g : T→E) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x=>f x (g x)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hf.prodMk hg)

private theorem bilinear {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (f g : ℝ→S→U) (mf : Measurable f.uncurry) (mg : Measurable g.uncurry)
    (hf : ∀p,Differentiable ℝ (f p)) (hg : ∀p,Differentiable ℝ (g p))
    (u w : S) (lam : ℝ→ℝ) (hLam : Measurable lam) :
    Measurable (fun q : ℝ×S=>B (f q.1) (g q.1) q.2 u (lam q.1 • w)) := by
  let : MeasurableSpace (S→L[ℝ]U) := borel _
  let : BorelSpace (S→L[ℝ]U) := ⟨rfl⟩
  have hF := V0808BorelSpatialJets.fderiv_joint f mf hf
  have hG := V0808BorelSpatialJets.fderiv_joint g mg hg
  have hU : Measurable (fun q : ℝ×S=>lam q.1 • w) :=
    (hLam.comp measurable_fst).smul measurable_const
  have hInner : Measurable (fun v : U×U=>inner ℝ v.1 v.2) := continuous_inner.measurable
  unfold B
  exact (hInner.comp ((applied (E:=S) (F:=U) _ _ hF hU).prodMk
    (applied (E:=S) (F:=U) _ _ hG measurable_const))).add
    (hInner.comp ((applied (E:=S) (F:=U) _ _ hF measurable_const).prodMk
      (applied (E:=S) (F:=U) _ _ hG hU)))

private theorem paid_fields {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (j : Fin n) (c : ℝ→ℝ) (mc : Measurable c) (f g : ℝ→S→U)
    (mf : Measurable f.uncurry) (mg : Measurable g.uncurry)
    (hf : ∀q,Differentiable ℝ (f q)) (hg : ∀q,Differentiable ℝ (g q)) :
    Measurable (fun q : ℝ×S=>∑i : Fin d,B (f q.1) (g q.1) q.2 (std i,0) (c q.1 • atom j (std i))) := by
  exact Finset.measurable_sum _ (fun i _=>bilinear f g mf mg hf hg (std i,0) (atom j (std i)) c mc)

set_option maxHeartbeats 4000000 in
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (R Ri : A→L[ℝ]A) (j : Fin n)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : ℝ→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (β : ℝ→ℝ) (mβ : Measurable β)
    (b t : ℝ→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i)) :
    let z := fun q y=>(β q)⁻¹ • Z (k (p q)) (b q) E y
    let L := fun q (y : S)=>Real.log (obs E (raw (k (p q)) (b q)) y/ref P r D y)
    let H := fun q y=>G (L q) y-lift (b q) (Z (k (p q)) (b q) E y)
    let W := fun q=>correction (k (p q)) (b q) (t q) E
    let u := fun q y=>β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    let lam := fun q=>β q*b q j
    Measurable (fun q : ℝ×S=>∑i : Fin d,B (z q.1) (u q.1) q.2 (std i,0) ((lam q.1)⁻¹ • atom j (std i))) ∧
    Measurable (fun q : ℝ×S=>∑i : Fin d,B (R ∘ W q.1) (Ri ∘ H q.1) q.2
      (std i,0) ((lam q.1)⁻¹ • atom j (std i))) := by
  intro z L H W u lam
  obtain ⟨mu,mH,mW,mz,_,cz,cu,cW,cH⟩ :=
    V0808GainChronologicalFieldBorel.fields (T:=ℝ) P hr D E hE hI k hk hK p mp hp β mβ b t mb mt
  let c : ℝ→ℝ := fun q=>(lam q)⁻¹
  have mc : Measurable c := (mβ.mul (mb j)).inv
  have mRH : Measurable (fun q : ℝ×S=>Ri (H q.1 q.2)) := Ri.continuous.measurable.comp mH
  have mRW : Measurable (fun q : ℝ×S=>R (W q.1 q.2)) := R.continuous.measurable.comp mW
  have first := paid_fields j c mc z u mz mu (fun q=>(cz q).differentiable_one)
    (fun q=>(cu q).differentiable_one)
  have second := paid_fields j c mc (fun q=>R ∘ W q) (fun q=>Ri ∘ H q) mRW mRH
    (fun q=>R.differentiable.comp (cW q).differentiable_one)
    (fun q=>Ri.differentiable.comp (cH q).differentiable_one)
  exact ⟨first,second⟩

end
end ColdStartV13.V0808GainStarNativePayBorel
#assert_standard_axioms ColdStartV13.V0808GainStarNativePayBorel.actual
#print axioms ColdStartV13.V0808GainStarNativePayBorel.actual
