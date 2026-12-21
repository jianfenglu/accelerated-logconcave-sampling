import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainStarNativePayBorel
import ColdStartV13.V0808GainNativeTangents
import ColdStartV13.V0808GainPairedSignedWindow
import ColdStartV13.VisitNativeChronologicalBridge
import ColdStartV13.VisitStackWholeTreePhysicalRadius
import ColdStartV13.V0808PaidGainHessian
import ColdStartV13.VisitActualNativeMomentumEnergy

/-! Native signed expectation after the common physical split. Both
payoffs have measurable ambient representatives on the exact lower
law. The expectation is still signed when the side is integrated. -/
namespace ColdStartV13.V0808GainStarSignedRead
open Set Filter MeasureTheory ProbabilityTheory ContinuousLinearMap
open VisitArrayConditioning (Space ArraySpace lift)
open VisitNativeAncestralDensity (State)
open ClockScheduledHstarPrice (Data)
open ClockScheduledRetainedColumn (Reduction Total)
open VisitActualTraceSlots (physicalCount)
open VisitStackAuxiliaryFullLabels (M size)
open VisitStackAuxiliaryTreeRestriction (select)
open VisitStackWholeTreePhysicalRadius (physicalRadius bounds)
open VisitPhysicalDiagonalMark (scale)
open VisitNativeTraceRead (atom)
open VisitNativeArrayBilinear (B G)
open VisitNativeBracketNormalization (fibreMap)
open VisitActualAngularMixed (Z correction)
open VisitActualNativeMomentumEnergy (observedMark)
open VisitActualMatrixAdjoint (std)
open VisitNativeTranslatedReference (ref)
open VisitChartContinuity (obs)
open VisitAmbientGainPDE (raw)
open VisitJointPhaseWhite (Joint)
open VisitSparePhysical (precisionGain)
open VisitCoefficientPhysicalPath (tangent full dot mass)
open VisitGeneralSideFrame (Frame)
open VisitGeneralGainClock (time)
open VisitRetainedOUProjection (retainedLower)
open V0808UniformGainColumn (uniformRetained uniformDirection)
open V0808GainNativeTangents (compactPath db)
open V0808PaidGainHessian (prior)
open V0808GainConditionalHaar.SideMap (side side_measurable)
open V0808GainConditionalHaar.SideReference (rejoin rejoin_measurable rejoin_side_split)
open V0808GainPhysicalSplitMap (split split_cont)
open scoped ContDiff ENNReal BigOperators ProbabilityTheory MeasureTheory
noncomputable section
variable {d h : ℕ}
local notation "X" => Space d
local notation "Y" => X×X
local notation "S" C:max => State d (M (Data.p C) h)
local notation "A" C:max => ArraySpace (M (Data.p C) h) d
local notation "j" C:max => Fin.last (physicalCount (Data.p C) h+size (Data.p C) h)
local notation "r" => (1-(1/2:ℝ)^2)

private def diag (C : Data d) : A C≃L[ℝ]A C :=
  scale (physicalRadius C.q) (fun i=>(bounds C.frame i).1.ne')

def value (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (ζ : Reduction C.p (h+1)) (θ s : ℝ) (k : ℝ→Joint X→ℝ) (p₀ : ℝ) (y : S C) : ℝ×ℝ :=
  let p := max 10 p₀
  let β := precisionGain p
  let b := compactPath (h:=h) p (uniformRetained ζ s) θ
  let t := db p (tangent β (uniformRetained ζ s θ) (uniformDirection ζ s))
  let lam := β*b (j C)
  let L := fun y=>Real.log (obs E (raw (k p) b) y/ref (prior C) r (lift c).adjoint y)
  let z := observedMark (k p) p b E
  let H := fun y=>G L y-lift b (Z (k p) b E y)
  let W := correction (k p) b t E
  let u := fun y=>β • ((lift b).adjoint (W y)+(lift t).adjoint (H y))
  let R := (diag (h:=h) C).toContinuousLinearMap
  let Ri := (diag (h:=h) C).symm.toContinuousLinearMap
  (∑i : Fin d,B z u y (std i,0) (lam⁻¹ • atom (j C) (std i)),
   ∑i : Fin d,B (R ∘ W) (Ri ∘ H) y (std i,0) (lam⁻¹ • atom (j C) (std i)))

def spare (C : Data d) (ζ : Reduction C.p (h+1)) (θ s p₀ : ℝ) : ℝ :=
  let p := max 10 p₀
  precisionGain p * compactPath (h:=h) p (uniformRetained ζ s) θ (j C)

private theorem parametricColumns (C : Data d) (ζ : Reduction C.p (h+1)) (θ s : ℝ) :
    let p := fun q : ℝ=>max 10 q
    let β := fun q=>precisionGain (p q)
    let b := fun q=>compactPath (h:=h) (p q) (uniformRetained ζ s) θ
    let t := fun q=>db (p q) (tangent (β q) (uniformRetained ζ s θ) (uniformDirection ζ s))
    Measurable p ∧ Measurable β ∧ (∀i,Measurable (fun q=>b q i)) ∧ (∀i,Measurable (fun q=>t q i)) := by
  intro p β b t
  have mp : Measurable p := measurable_const.max measurable_id
  have mβ : Measurable β := by unfold β precisionGain; fun_prop
  let f := fun q=>full (β q) (uniformRetained ζ s θ)
  let g := fun q=>tangent (β q) (uniformRetained ζ s θ) (uniformDirection ζ s)
  let N := Total C.p (h+1)
  have mF : ∀i : Fin (N+1),Measurable (fun q=>f q i) := by
    refine Fin.lastCases ?_ (fun i=>?_)
    · simpa only [N,f,full,Fin.lastCases_last] using
        ((mβ.pow_const 2).sub_const (mass (uniformRetained ζ s θ))).sqrt
    · simpa only [f,full,Fin.lastCases_castSucc] using
        (show Measurable (fun _ : ℝ=>uniformRetained ζ s θ i) from measurable_const)
  have mG : ∀i : Fin (N+1),Measurable (fun q=>g q i) := by
    refine Fin.lastCases ?_ (fun i=>?_)
    · simpa only [N,g,tangent,Fin.lastCases_last,Pi.div_def] using
        (measurable_const.div (((mβ.pow_const 2).sub_const (mass (uniformRetained ζ s θ))).sqrt) :
          Measurable (fun q=>-(dot (uniformRetained ζ s θ) (uniformDirection ζ s))/
            √((β q)^2-mass (uniformRetained ζ s θ))))
    · simpa only [g,tangent,Fin.lastCases_castSucc] using
        (show Measurable (fun _ : ℝ=>uniformDirection ζ s i) from measurable_const)
  exact ⟨mp,mβ,fun i=>(mF (select i)).div mβ,fun i=>(mG (select i)).div mβ⟩

theorem borel (C : Data d) (E : S C≃S C) (c : Fin (M C.p h)→ℝ)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (ζ : Reduction C.p (h+1)) (θ s : ℝ) (k : ℝ→Joint X→ℝ)
    (mk : Measurable k.uncurry) (hk : ∀p,10≤p→ContDiff ℝ 2 (k p) ∧ ∀y,0<k p y) :
    Measurable (value C E c ζ θ s k).uncurry ∧ Measurable (spare C ζ θ s) := by
  let : IsProbabilityMeasure (prior C) := V0808PaidGainHessian.prior_probability C
  obtain ⟨mp,mβ,mb,mt⟩ := parametricColumns C ζ θ s
  let p := fun q : ℝ=>max 10 q
  let β := fun q=>precisionGain (p q)
  let b := fun q=>compactPath (h:=h) (p q) (uniformRetained ζ s) θ
  let t := fun q=>db (p q) (tangent (β q) (uniformRetained ζ s θ) (uniformDirection ζ s))
  obtain ⟨h₁,h₂⟩ := V0808GainStarNativePayBorel.actual (prior C) (by norm_num : 0<r)
    (lift c).adjoint E hE hI (diag (h:=h) C).toContinuousLinearMap (diag C).symm.toContinuousLinearMap
    (j C) k mk hk p mp (fun _=>le_max_left _ _) β mβ b t mb mt
  have hz : ∀q y,(β q)⁻¹ • Z (k (p q)) (b q) E y=observedMark (k (p q)) (p q) (b q) E y := by
    intro q y
    simp only [Z,Function.comp_apply,observedMark,VisitActualPhaseMomentumL2.score,
      VisitActualNativeMomentumEnergy.rawRead,VisitGainNativeSpare.momentum,gradient,β,map_smul]
  simp_rw [hz] at h₁
  exact ⟨h₁.prodMk h₂,mβ.mul (mb (j C))⟩

/-- Elementary Fubini transport for a pair of exact signed payoffs.
The individual integrability, not integrability only of their sum,
is what permits both conditional expectations to be identified. -/
theorem transport {n : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
    (J : Fin n) (Γ : Measure (State d n)) (P : Measure (ArraySpace n d)) [IsProbabilityMeasure P]
    (low : Kernel (ArraySpace n d) Y) [IsMarkovKernel low]
    (hSplit : Γ.map (side ∘ split J)=P ⊗ₘ low)
    (D₁ : ArraySpace n d→Frame (Fin d) (Fin d)) (D₂ : ArraySpace n d→Frame (Fin d) K)
    (v p : ℝ) {lam : ℝ} (hlam : lam≠0)
    (T₁ T₂ Q : State d n→ℝ) (i₁ : Integrable T₁ Γ) (i₂ : Integrable T₂ Γ) (iQ : Integrable Q Γ)
    (h : ∀ᵐ w ∂P,
      low w=retainedLower (D₁ w).μ (time (D₁ w).gain v p) ∧
      low w=retainedLower (D₂ w).μ (time (D₂ w).gain v p) ∧
      ∀y : Y, T₁ (fibreMap J w y)=lam⁻¹^2*(D₁ w).pay v p y ∧
        T₂ (fibreMap J w y)=lam⁻¹^2*(D₂ w).pay v p y ∧
        Q (fibreMap J w y)=lam⁻¹^2*((D₁ w).pay v p y+(D₂ w).pay v p y)) :
    (∫y,Q y ∂Γ)=lam⁻¹^2*((∫w,(D₁ w).E v p ∂P)+(∫w,(D₂ w).E v p ∂P)) := by
  let re := rejoin (d:=d) J
  have hm : Measurable re := rejoin_measurable J
  have hMap : (P ⊗ₘ low).map re=Γ := by
    rw [←hSplit,Measure.map_map hm (side_measurable.comp (split_cont J).measurable),
      show re ∘ (side ∘ split J)=id from funext (rejoin_side_split J),Measure.map_id]
  have hFst : Measure.QuasiMeasurePreserving Prod.fst (P ⊗ₘ low) P := by
    refine ⟨measurable_fst,?_⟩
    change (P ⊗ₘ low).fst ≪ P
    rw [Measure.fst_compProd]
  have hh := hFst.ae h
  have e₁ : (fun w : ArraySpace n d×Y=>T₁ (fibreMap J w.1 w.2)) =ᵐ[P ⊗ₘ low]
      fun w=>lam⁻¹^2*(D₁ w.1).pay v p w.2 := hh.mono (fun w hw=>(hw.2.2 w.2).1)
  have e₂ : (fun w : ArraySpace n d×Y=>T₂ (fibreMap J w.1 w.2)) =ᵐ[P ⊗ₘ low]
      fun w=>lam⁻¹^2*(D₂ w.1).pay v p w.2 := hh.mono (fun w hw=>(hw.2.2 w.2).2.1)
  have eQ : (fun w : ArraySpace n d×Y=>Q (fibreMap J w.1 w.2)) =ᵐ[P ⊗ₘ low]
      fun w=>lam⁻¹^2*((D₁ w.1).pay v p w.2+(D₂ w.1).pay v p w.2) :=
    hh.mono (fun w hw=>(hw.2.2 w.2).2.2)
  have c : lam⁻¹^2≠0 := pow_ne_zero _ (inv_ne_zero hlam)
  have ip₁ := V0808GainPairedSignedWindow.lower_pay_integrable J Γ P low hSplit T₁ i₁ _ c e₁
  have ip₂ := V0808GainPairedSignedWindow.lower_pay_integrable J Γ P low hSplit T₂ i₂ _ c e₂
  have eq₁ : (∫w,(D₁ w.1).pay v p w.2 ∂P ⊗ₘ low)=∫w,(D₁ w).E v p ∂P := by
    rw [Measure.integral_compProd ip₁]
    apply integral_congr_ae
    filter_upwards [h] with w hw
    rw [Frame.E,hw.1]
  have eq₂ : (∫w,(D₂ w.1).pay v p w.2 ∂P ⊗ₘ low)=∫w,(D₂ w).E v p ∂P := by
    rw [Measure.integral_compProd ip₂]
    apply integral_congr_ae
    filter_upwards [h] with w hw
    rw [Frame.E,hw.2.1]
  have iQ' : AEStronglyMeasurable Q ((P ⊗ₘ low).map re) := hMap.symm ▸ iQ.aestronglyMeasurable
  rw [←hMap,integral_map hm.aemeasurable iQ']
  change (∫w,Q (fibreMap J w.1 w.2) ∂P ⊗ₘ low)=_
  rw [integral_congr_ae eQ,integral_const_mul,integral_add ip₁ ip₂,eq₁,eq₂]

end
end ColdStartV13.V0808GainStarSignedRead
#assert_standard_axioms ColdStartV13.V0808GainStarSignedRead.borel
#assert_standard_axioms ColdStartV13.V0808GainStarSignedRead.transport
#print axioms ColdStartV13.V0808GainStarSignedRead.transport
