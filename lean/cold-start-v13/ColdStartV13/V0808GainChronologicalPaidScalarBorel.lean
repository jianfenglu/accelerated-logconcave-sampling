import ColdStartV13.V0808GainChronologicalFieldBorel

namespace ColdStartV13.V0808GainChronologicalPaidScalarBorel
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
variable {d n : ℕ} {T : Type*} [MeasurableSpace T]
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" => State d n
local notation "A" => ArraySpace n d

private theorem bilinear {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (f g : T→S→U) (mf : Measurable f.uncurry) (mg : Measurable g.uncurry)
    (hf : ∀p,Differentiable ℝ (f p)) (hg : ∀p,Differentiable ℝ (g p))
    (u w : S) (compScale : T→ℝ) (hcompScale : Measurable compScale) :
    Measurable (fun q : T×S=>B (f q.1) (g q.1) q.2 u (compScale q.1 • w)) := by
  let : MeasurableSpace (S→L[ℝ]U) := borel _
  let : BorelSpace (S→L[ℝ]U) := ⟨rfl⟩
  have hF := V0808BorelSpatialJets.fderiv_joint f mf hf
  have hG := V0808BorelSpatialJets.fderiv_joint g mg hg
  have hU : Measurable (fun q : T×S=>compScale q.1 • w) :=
    (hcompScale.comp measurable_fst).smul measurable_const
  have hInner : Measurable (fun v : U×U=>inner ℝ v.1 v.2) := continuous_inner.measurable
  unfold B
  exact (hInner.comp ((V0808GainChronologicalFieldBorel.applied (U:=S) (F:=U) _ _ hF hU).prodMk
    (V0808GainChronologicalFieldBorel.applied (U:=S) (F:=U) _ _ hG measurable_const))).add
    (hInner.comp ((V0808GainChronologicalFieldBorel.applied (U:=S) (F:=U) _ _ hF measurable_const).prodMk
      (V0808GainChronologicalFieldBorel.applied (U:=S) (F:=U) _ _ hG hU)))

private theorem paid_fields {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] [MeasurableSpace U] [BorelSpace U]
    (j : Fin n) (c : T→ℝ) (mc : Measurable c) (f g : T→S→U)
    (mf : Measurable f.uncurry) (mg : Measurable g.uncurry)
    (hf : ∀q,Differentiable ℝ (f q)) (hg : ∀q,Differentiable ℝ (g q)) :
    Measurable (fun q : T×S=>∑i : Fin d,B (f q.1) (g q.1) q.2 (std i,0) (c q.1 • atom j (std i))) := by
  exact Finset.measurable_sum _ (fun i _=>bilinear f g mf mg hf hg (std i,0) (atom j (std i)) c mc)

set_option maxHeartbeats 1100000 in
theorem actual (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (R Ri : A→L[ℝ]A) (j : Fin n)
    (k : ℝ→Joint X→ℝ) (hk : Measurable k.uncurry)
    (hK : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀x,0<k p x)
    (p : T→ℝ) (mp : Measurable p) (hp : ∀q,10≤p q)
    (β : T→ℝ) (mβ : Measurable β)
    (b t : T→Fin n→ℝ) (mb : ∀i,Measurable (fun q=>b q i)) (mt : ∀i,Measurable (fun q=>t q i)) :
    let z := fun q y=>(β q)⁻¹ • Z (k (p q)) (b q) E y
    let L := fun q (y : S)=>Real.log (obs E (raw (k (p q)) (b q)) y/ref P r D y)
    let H := fun q y=>G (L q) y-lift (b q) (Z (k (p q)) (b q) E y)
    let W := fun q=>correction (k (p q)) (b q) (t q) E
    let u := fun q y=>β q • ((lift (b q)).adjoint (W q y)+(lift (t q)).adjoint (H q y))
    let compScale := fun q=>β q*b q j
    Measurable (fun q : T×S=>∑i : Fin d,B (z q.1) (u q.1) q.2 (std i,0) ((compScale q.1)⁻¹ • atom j (std i))) ∧
    Measurable (fun q : T×S=>∑i : Fin d,B (R ∘ W q.1) (Ri ∘ H q.1) q.2
      (std i,0) ((compScale q.1)⁻¹ • atom j (std i))) := by
  intro z L H W u compScale
  obtain ⟨mu,mH,mW,mz,_,cz,cu,cW,cH⟩ :=
    V0808GainChronologicalFieldBorel.fields P hr D E hE hI k hk hK p mp hp β mβ b t mb mt
  let c : T→ℝ := fun q=>(compScale q)⁻¹
  have mc : Measurable c := (mβ.mul (mb j)).inv
  have mRH : Measurable (fun q : T×S=>Ri (H q.1 q.2)) := Ri.continuous.measurable.comp mH
  have mRW : Measurable (fun q : T×S=>R (W q.1 q.2)) := R.continuous.measurable.comp mW
  have first := paid_fields j c mc z u mz mu (fun q=>(cz q).differentiable_one)
    (fun q=>(cu q).differentiable_one)
  have second := paid_fields j c mc (fun q=>R ∘ W q) (fun q=>Ri ∘ H q) mRW mRH
    (fun q=>R.differentiable.comp (cW q).differentiable_one)
    (fun q=>Ri.differentiable.comp (cH q).differentiable_one)
  exact ⟨first,second⟩

end
end ColdStartV13.V0808GainChronologicalPaidScalarBorel
#assert_standard_axioms ColdStartV13.V0808GainChronologicalPaidScalarBorel.actual
