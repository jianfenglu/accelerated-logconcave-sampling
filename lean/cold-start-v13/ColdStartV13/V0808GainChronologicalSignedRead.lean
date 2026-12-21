import ColdStartV13.StandardAxiomAudit
import ColdStartV13.V0808GainChronologicalMixedMarks
import ColdStartV13.V0808GainPhysicalMixedSplit
import ColdStartV13.V0808GainNativeHighCostSplit

/-! The original pair of lower multipliers, including the radius
scaling in B₂, on the literal held physical side. -/
namespace ColdStartV13.V0808GainChronologicalSignedRead
open Set MeasureTheory ProbabilityTheory ContinuousLinearMap
open ColdStartV13.VisitArrayConditioning ColdStartV13.VisitNativeAncestralDensity
open ColdStartV13.ClockScheduledRetainedColumn (Reduction Total)
open ColdStartV13.VisitCoefficientPhysicalPath (retained)
open ColdStartV13.VisitStackAuxiliaryTreeRestriction (body)
open ColdStartV13.VisitStackAuxiliaryFullLabels (M size)
open ColdStartV13.VisitActualTraceSlots (physicalCount)
open ColdStartV13.VisitStackAuxiliaryFixedLengthColumn (column)
open ColdStartV13.VisitNativeTraceRead (peek atom)
open ColdStartV13.VisitSparePhysical (precisionGain)
open ColdStartV13.VisitJointPhaseWhite (Joint)
open ColdStartV13.VisitActualNativeMomentumEnergy (observedMark)
open ColdStartV13.VisitActualAngularMixed (correction)
open ColdStartV13.VisitNativeArrayBilinear (B)
open ColdStartV13.V0808GainNormalizedAngularMarks (physical wMatrix)
open ColdStartV13.V0808GainChronologicalMixedMarks (sidePoint direction firstMark secondMark)
open ColdStartV13.VisitNativeAugmentedTest (intoN)
open ColdStartV13.V0808GainNativeHighCostSplit (fixedMultiplier fixedMultiplier_smooth)
open ColdStartV13.VisitNativeBracketNormalization (fibreMap)
open ColdStartV13.VisitPositionMixedScore (momScore momScore_smooth)
open ColdStartV13.VisitActualMatrixAdjoint (std)
open ColdStartV13.VisitGeneralSideFrame (Frame)
open scoped ContDiff
noncomputable section
variable {grid h d : ℕ}
local notation "X" => Space d
local notation "N" => (physicalCount grid h+size grid h)
local notation "j" => Fin.last N
local notation "m" => M grid h
local notation "S" => State d m
local notation "A" => ArraySpace m d

theorem multipliers (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (R : A→L[ℝ]A) (E : S≃S) (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀w,D (atom j w).2=0)
    (hSp : ∀y,peek j (E y)=peek j y) (hShift : ∀y u,E (y+atom j u)=E y+atom j u)
    (ζ : Reduction grid (h+1)) (u : Fin (Total grid (h+1))→ℝ) (s : ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    {p : ℝ} (hp : 10≤p) (a : A) (U : X×X→ℝ) :
    let b := column ζ s p
    let v := direction ζ u s p
    let α := precisionGain p*b j
    let η' := Fin.snoc (fun i : Fin N=>u (body (p:=grid) (h:=h) i)) 0
    let Y := fibreMap j a
    let z := observedMark k p b E
    let W := fun y=>R (correction k b v E y)
    let M₂ := intoN (fixedMultiplier E R a η')
    α≠0 →
    (∀q,momScore U q=α • z (Y q)) →
    z ∘ Y=(fun q=>α⁻¹ • ((ContinuousLinearMap.id ℝ X).adjoint (momScore U q))) ∧
    W ∘ Y=(fun q=>α⁻¹ • ((M₂ q.1).adjoint (momScore U q))) := by
  intro b v α η' Y z W M₂ hα hMark
  have hpβ : precisionGain p≠0 := (Real.sqrt_pos.mpr
    (div_pos (by linarith : 0<p) (by linarith : 0<1+p))).ne'
  have hV : physical j (precisionGain p) v=η' :=
    V0808GainFixedPhysicalColumns.actual (retained grid (h+1) ζ s) u hp
  constructor
  · funext q
    simp only [Function.comp_apply,adjoint_id,id_apply,hMark,smul_smul,inv_mul_cancel₀ hα,one_smul]
  · funext q
    let y := Y q
    have hy : y=sidePoint a q+atom j q.2 := rfl
    have hh := (V0808GainNormalizedAngularMarks.actual P hr D R E hE hI hX j hD hSp
      hShift k hk hkP b v p hpβ y).2.1
    have he := (V0808GainNormalizedAngularMarks.held P hr D E hE hI j hD hSp hShift
      (physical j (precisionGain p) b) η' (sidePoint a q) q.2).2.1
    have hEq : wMatrix E η' y=wMatrix E η' (sidePoint a q) :=
      (congrArg (wMatrix E η') hy).trans he
    change R (correction k b v E y)=α⁻¹ • ((M₂ q.1).adjoint (momScore U q))
    rw [hh,hV,hEq,hMark]
    change R (wMatrix E η' (sidePoint a q) (z y)) =
      α⁻¹ • ((fixedMultiplier E R a η' q.1).adjoint.adjoint (α • z y))
    rw [adjoint_adjoint,map_smul,smul_smul,inv_mul_cancel₀ hα,one_smul]; rfl

/-- Sum both native B traces exactly, before taking the retained-side
average or absolute value. The scalar is the original inverse spare
squared, on both terms. -/
theorem signed (P : Measure X) [IsProbabilityMeasure P] {r : ℝ} (hr : 0<r)
    (D : A→L[ℝ]X) (R I : A→L[ℝ]A) (E : S≃S)
    (hE : ContDiff ℝ 3 E) (hI : ContDiff ℝ 3 E.symm)
    (hX : ∀y,(E y).1=y.1) (hD : ∀w,D (atom j w).2=0)
    (hSp : ∀y,peek j (E y)=peek j y) (hShift : ∀y u,E (y+atom j u)=E y+atom j u)
    (ζ : Reduction grid (h+1)) (u : Fin (Total grid (h+1))→ℝ) (s : ℝ)
    (k : Joint X→ℝ) (hk : ContDiff ℝ 2 k) (hkP : ∀z,0<k z)
    {p : ℝ} (hp : 10≤p) (a : A) (U : X×X→ℝ) (hU : ContDiff ℝ 2 U)
    (F₁ : Frame (Fin d) (Fin d)) (F₂ : Frame (Fin d) (Fin m×Fin d))
    (pHi : ℝ) (q : X×X) :
    let b := column ζ s p
    let v := direction ζ u s p
    let α := precisionGain p*b j
    let η' := Fin.snoc (fun i : Fin N=>u (body (p:=grid) (h:=h) i)) 0
    let Y := fibreMap j a
    let z := observedMark k p b E
    let W := fun y=>R (correction k b v E y)
    let f₁ := firstMark P r D E k b v p
    let f₂ := secondMark P r D E I k b
    let M₂ := intoN (fixedMultiplier E R a η')
    α≠0 → (∀q,momScore U q=α • z (Y q)) →
    F₁.N=(fun _=>ContinuousLinearMap.id ℝ X) → F₂.N=M₂ →
    F₁.lo pHi p=U → F₂.lo pHi p=U →
    f₁ ∘ Y=F₁.φ p → f₂ ∘ Y=F₂.φ p →
    Differentiable ℝ z → Differentiable ℝ W → Differentiable ℝ f₁ → Differentiable ℝ f₂ →
    (∑i : Fin d,B z f₁ (Y q) (std i,0) (α⁻¹ • atom j (std i)))+
    (∑i : Fin d,B W f₂ (Y q) (std i,0) (α⁻¹ • atom j (std i)))=
      (α⁻¹)^2*(F₁.pay pHi p q+F₂.pay pHi p q) := by
  intro b v α η' Y z W f₁ f₂ M₂ hα hMark hN₁ hN₂ hL₁ hL₂ hf₁ hf₂ hz hW h₁ h₂
  obtain ⟨hg₁,hg₂⟩ := multipliers P hr D R E hE hI hX hD hSp hShift ζ u s k hk hkP hp a U hα hMark
  have hg₁' : z ∘ Y=fun x=>α⁻¹ • ((F₁.N x.1).adjoint (momScore (F₁.lo pHi p) x)) := by
    rw [hN₁,hL₁]
    exact hg₁
  have hg₂' : W ∘ Y=fun x=>α⁻¹ • ((F₂.N x.1).adjoint (momScore (F₂.lo pHi p) x)) := by
    rw [hN₂,hL₂]
    exact hg₂
  have hDiff₁ : DifferentiableAt ℝ (fun x=>(F₁.N x.1).adjoint (momScore (F₁.lo pHi p) x)) q := by
    rw [hL₁,hN₁]
    simpa only [adjoint_id,id_apply] using (momScore_smooth U hU).differentiable_one q
  have hDiff₂ : DifferentiableAt ℝ (fun x=>(F₂.N x.1).adjoint (momScore (F₂.lo pHi p) x)) q := by
    rw [hL₂,hN₂]
    have hM := fixedMultiplier_smooth E hE hI R a η'
    simp only [M₂,intoN,adjoint_adjoint]
    exact (((hM.differentiable (by norm_num)).comp differentiable_fst).clm_apply
      (momScore_smooth U hU).differentiable_one) q
  rw [V0808GainPhysicalMixedSplit.canonical_trace z f₁ hz h₁ F₁ pHi p α j a q hg₁' hf₁ hDiff₁,
    V0808GainPhysicalMixedSplit.canonical_trace W f₂ hW h₂ F₂ pHi p α j a q hg₂' hf₂ hDiff₂]
  ring

end
end ColdStartV13.V0808GainChronologicalSignedRead
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSignedRead.multipliers
#assert_standard_axioms ColdStartV13.V0808GainChronologicalSignedRead.signed
